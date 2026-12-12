/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TableauChase

/-!
# Chase tests for functional and join dependencies

This module uses the tableau chase to test implication of functional and join dependencies,
and losslessness of a decomposition into finitely many schemes.

* `jdTableau`: the tableau query of a join dependency built from supplied labels, the usual
  fresh tableau when the labelling is injective.
* `impliesJD_of_summary_mem`: if a reachable tableau query contains its summary among its
  rows, the chased dependencies imply the join dependency.
* `impliesJD_iff_summary_mem`: for terminal chase results, implication holds if and only if
  the summary is among the rows (Abiteboul–Hull–Vianu, Theorem 8.4.12(b)).
* `LosslessDecomposition` and the lossless-join test `losslessDecomposition_iff_summary_mem`,
  with `losslessDecomposition_iff_impliesJD` tying losslessness to implication of `⋈[l]` and
  `losslessDecomposition_pair_iff` tying the two-scheme case to `LosslessJoin`.
* `fdTableau` and `impliesFD_iff_column_card_eq_one`: the two-row tableau and singleton-column
  test for implication of a functional dependency (Abiteboul, Hull and Vianu, Theorem 8.4.12(a);
  the trivial case where the right-side attribute lies in the determinant is derived here).

Uniqueness of terminal chase results is outside this module; no result here depends on it.

Abiteboul–Hull–Vianu's condition "tσ ∈ T" is stated as `q.summary ∈ q.rows` for every terminal
chase result `q`. Sufficiency holds for any reachable tableau query and any value type, while
necessity uses an embedding of the variables into the values.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 8.4. The Lean definitions and proofs are original.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.TableauChase

open TableauQuery

/-! ### The tableau query of a join dependency -/

/-- **Tableau query of a join dependency.** Let `j` be a join dependency over the finite input
attribute type `A` (`j.IsOver Finset.univ`: every attribute lies in some scheme), and let
`x : A → V` and `y : Fin j.schemes.length → A → V` be supplied labels. The tableau has, for each
position `i` of the scheme list of `j` with scheme `X`, the free tuple whose entry at `b` is
`x b` if `b ∈ X` and `y i b` otherwise; the summary is `x`, so the output index type is `A`. The
rows form the usual fresh tableau of `j`, with distinguished variables `x` and pairwise distinct
nondistinguished variables `y`, when the combined labelling `Sum.elim x (fun p => y p.1 p.2)` is
injective. The constructor does not require this, and the implication theorems below assume it
as `hxy`; without it the rows can collapse, and with `y i b = x b` every row is the summary. The
signature carries `[DecidableEq A]` and `[DecidableEq V]`. -/
def jdTableau {A V : Type*} [Fintype A] [DecidableEq A] [DecidableEq V] (j : JD A)
    (hj : j.IsOver Finset.univ) (x : A → V) (y : Fin j.schemes.length → A → V) :
    TableauQuery A V A where
  rows := Finset.univ.image fun i b => if b ∈ j.schemes[i] then x b else y i b
  summary := x
  summary_mem o := by
    have key : ∀ l : List (Finset A), o ∈ schemaUnion l → ∃ X ∈ l, o ∈ X := by
      intro l
      induction l with
      | nil => simp [schemaUnion]
      | cons S l ih =>
        intro h
        simp only [schemaUnion, List.foldr_cons, Finset.mem_union] at h
        rcases h with h | h
        · exact ⟨S, List.mem_cons_self, h⟩
        · obtain ⟨X, hX, hoX⟩ := ih h
          exact ⟨X, List.mem_cons_of_mem _ hX, hoX⟩
    have ho : o ∈ schemaUnion j.schemes := by
      rw [show schemaUnion j.schemes = Finset.univ from hj]
      exact Finset.mem_univ o
    obtain ⟨X, hX, hoX⟩ := key j.schemes ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, hi⟩), o, by simp [hoX]⟩

/-- **Lossless decomposition into finitely many schemes.** For a finite attribute type `A` with
decidable equality, a type `D` of values with decidable equality, a finite set `F` of functional
dependencies and a list `l` of schemes, the decomposition of the schema `A` into `l` is lossless
for `F` with values in `D` when every finite relation `r` over `A` with values in `D` that
satisfies `F` on `A` (`SatisfiesOn F Finset.univ r`) is the natural join of its projections onto
the schemes of `l`. The definition does not require `l` to cover `A`;
`losslessDecomposition_iff_impliesJD` does. -/
def LosslessDecomposition (D : Type*) {A : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    (F : Finset (FD A)) (l : List (Finset A)) : Prop :=
  ∀ r : Finset (Tuple A D), IsOver Finset.univ r → SatisfiesOn F Finset.univ r →
    joinProjections l r = r

variable {A V D : Type*} [Fintype A] [DecidableEq A] [LinearOrder V] [DecidableEq D]
  {F : Finset (FD A)} {J : Finset (JD A)}

/-! ### The chase and implication of join dependencies -/

/-- The join of the projections of the empty relation over a nonempty list of schemes is
empty. -/
private theorem joinProjections_empty_of_ne_nil {l : List (Finset A)} (hl : l ≠ []) :
    joinProjections l (∅ : Finset (Tuple A D)) = ∅ := by
  cases l with
  | nil => exact absurd rfl hl
  | cons S l =>
    rw [joinProjections_cons]
    simp only [project, Finset.image_empty]
    ext t
    simp [mem_join]

omit [Fintype A] [LinearOrder V] [DecidableEq D] in
/-- For an attribute type `A` with decidable equality, a join dependency `j`, a scheme index
`i : Fin j.schemes.length`, labels `x : A → V` and `y : Fin j.schemes.length → A → V`, and a
valuation `ν : V → D`, the valuation of the row `fun b => if b ∈ j.schemes[i] then x b else y i b`
has the same restriction to `j.schemes[i]` as the valuation of `x`. -/
private theorem valuate_jdRow_restrict {j : JD A} (x : A → V) (y : Fin j.schemes.length → A → V)
    (ν : V → D) (i : Fin j.schemes.length) :
    (valuate ν fun b => if b ∈ j.schemes[i] then x b else y i b).restrict j.schemes[i] =
      (valuate ν x).restrict j.schemes[i] := by
  funext b
  by_cases hb : b ∈ j.schemes[i] <;> simp only [Tuple.restrict_apply, valuate, hb, ↓reduceIte]

/-- **The chase test is sufficient for implication.** Over a finite attribute type `A` with
decidable equality, linearly ordered variables and values `D` with decidable equality, let `F`
be a finite set of functional dependencies and `J` a finite set of join dependencies, let every
join dependency of `J` and the join dependency `j` be over `A` (`IsOver Finset.univ`), and let
the distinguished variables `x` and the nondistinguished variables `y` be pairwise distinct (the
map `Sum.elim x (fun p => y p.1 p.2)` is injective). If some tableau query `q` reached from
`jdTableau j hj x y` by finitely many chase steps for `F` and `J` has its summary among its
rows, then `F` and `J` imply `j` over `A` with values in `D`. -/
theorem impliesJD_of_summary_mem (hJ : ∀ j' ∈ J, j'.IsOver Finset.univ) {j : JD A}
    (hj : j.IsOver Finset.univ) {x : A → V} {y : Fin j.schemes.length → A → V}
    (hxy : Function.Injective (Sum.elim x fun p : Fin j.schemes.length × A => y p.1 p.2))
    {q : TableauQuery A V A}
    (hq : Relation.ReflTransGen (ChaseStep F J) (jdTableau j hj x y) q)
    (hmem : q.summary ∈ q.rows) : ImpliesJD D Finset.univ F J j := by
  refine ⟨hJ, hj, fun r hr hF hJr => ?_⟩
  change joinProjections j.schemes r = r
  ext t
  constructor
  · intro htmem
    by_cases hD : Nonempty D
    · obtain ⟨d₀⟩ := hD
      classical
      have hmemJP := (mem_joinProjections hr j.schemes
        (fun S _ => Finset.subset_univ _)).mp htmem
      have htU : t.IsOver Finset.univ := by
        have h1 := hmemJP.1
        rwa [hj] at h1
      choose f hf using fun b =>
        Option.isSome_iff_exists.mp ((htU b).2 (Finset.mem_univ b))
      have hcover : ∀ i : Fin j.schemes.length,
          ∃ s ∈ r, s.restrict j.schemes[i] = t.restrict j.schemes[i] := by
        intro i
        have hXi : j.schemes[i] ∈ j.schemes :=
          List.mem_iff_getElem.mpr ⟨i.val, i.isLt, rfl⟩
        have hproj := hmemJP.2 _ hXi
        obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hproj
        exact ⟨s, hs, hseq⟩
      choose s hsr hseq using hcover
      choose g hg using fun i b =>
        Option.isSome_iff_exists.mp (((hr _ (hsr i)) b).2 (Finset.mem_univ b))
      set e : A ⊕ (Fin j.schemes.length × A) → V :=
        Sum.elim x (fun p : Fin j.schemes.length × A => y p.1 p.2)
      set gv : A ⊕ (Fin j.schemes.length × A) → D :=
        Sum.elim f (fun p : Fin j.schemes.length × A => g p.1 p.2)
      set ν : V → D :=
        fun v => if h : ∃ a', e a' = v then gv (Classical.choose h) else d₀
      have hν : ∀ a, ν (e a) = gv a := by
        intro a
        have hex : ∃ a', e a' = e a := ⟨a, rfl⟩
        change (if h : ∃ a', e a' = e a then gv (Classical.choose h) else d₀) = gv a
        rw [dite_eq_left hex]
        exact congrArg gv (hxy (Classical.choose_spec hex))
      have hνx : ∀ b, ν (x b) = f b := fun b => hν (Sum.inl b)
      have hνy : ∀ i b, ν (y i b) = g i b := fun i b => hν (Sum.inr (i, b))
      have hνt : valuate ν x = t := by
        funext b
        change some (ν (x b)) = t b
        rw [hνx, hf b]
      have hmemTb : t ∈ (jdTableau j hj x y).answers r := by
        refine ⟨ν, ?_, hνt.symm⟩
        · intro u hu
          obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hu
          have hEq : valuate ν
              ((fun i b => if b ∈ j.schemes[i] then x b else y i b) i) = s i := by
            funext b
            by_cases hb : b ∈ j.schemes[i]
            · have hrow := congrFun (valuate_jdRow_restrict x y ν i) b
              rw [hνt, ← hseq i] at hrow
              simpa only [Tuple.restrict_apply, hb, ↓reduceIte] using hrow
            · change some (ν (if b ∈ j.schemes[i] then x b else y i b)) = s i b
              rw [ite_eq_right hb, hνy, ← hg i b]
          rw [← heq]
          change valuate ν ((fun i b => if b ∈ j.schemes[i] then x b else y i b) i) ∈ r
          rw [hEq]
          exact hsr i
      have hans := answers_eq_of_reflTransGen hq hr hF hJr
      rw [← hans] at hmemTb
      obtain ⟨ν', hrows', rfl⟩ := hmemTb
      exact hrows' _ hmem
    · have hall : ∀ o : Option D, o = none := by
        intro o
        cases o with
        | none => rfl
        | some d => exact absurd ⟨d⟩ hD
      have heq : ∀ t₁ t₂ : Tuple A D, t₁ = t₂ := fun t₁ t₂ => funext fun a => by
        rw [hall (t₁ a), hall (t₂ a)]
      by_cases hrne : r.Nonempty
      · obtain ⟨s₀, hs₀⟩ := hrne
        rw [heq t s₀]
        exact hs₀
      · rw [Finset.not_nonempty_iff_eq_empty] at hrne
        subst hrne
        by_cases hl : j.schemes = []
        · have hlen : j.schemes.length = 0 := List.length_eq_zero_iff.mpr hl
          have hbase : ¬ (jdTableau j hj x y).rows.Nonempty := by
            intro hne
            obtain ⟨u, hu⟩ := hne
            obtain ⟨i, -, -⟩ := Finset.mem_image.mp hu
            exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le i.isLt (le_of_eq hlen))
          have key : ∀ {q' : TableauQuery A V A},
              Relation.ReflTransGen (ChaseStep F J) (jdTableau j hj x y) q' →
              q'.rows.Nonempty → ∃ j' ∈ J, j'.schemes = [] := by
            intro q' hstep
            induction hstep with
            | refl =>
              intro hne
              exact absurd hne hbase
            | tail _ hst ih =>
              intro hne
              cases hst with
              | fd _ _ _ _ _ _ =>
                apply ih
                obtain ⟨w, hw⟩ := hne
                obtain ⟨w₀, hw₀, -⟩ := Finset.mem_image.mp hw
                exact ⟨w₀, hw₀⟩
              | @jd j' _ hj'J _ hcov =>
                by_contra hP
                have hmid :=
                  Finset.not_nonempty_iff_eq_empty.mp (fun h => hP (ih h))
                have hschemes : j'.schemes = [] := by
                  by_contra hne'
                  obtain ⟨X, hX⟩ : ∃ X, X ∈ j'.schemes := by
                    match hY : j'.schemes with
                    | [] => exact absurd hY hne'
                    | Y :: _ => exact ⟨Y, List.mem_cons_self⟩
                  obtain ⟨w, hw, -⟩ := hcov X hX
                  rw [hmid] at hw
                  exact Finset.notMem_empty w hw
                exact hP ⟨j', hj'J, hschemes⟩
          obtain ⟨j', hj'J, hjsch⟩ := key hq ⟨_, hmem⟩
          have hcontra : joinProjections j'.schemes (∅ : Finset (Tuple A D)) = ∅ :=
            hJr j' hj'J
          rw [hjsch] at hcontra
          have hjU : joinProjections ([] : List (Finset A)) (∅ : Finset (Tuple A D)) =
              joinUnit D := rfl
          rw [hjU] at hcontra
          exact absurd hcontra (by simp [joinUnit])
        · rw [joinProjections_empty_of_ne_nil hl] at htmem
          exact absurd htmem (Finset.notMem_empty t)
  · intro htr
    rw [mem_joinProjections hr j.schemes (fun S _ => Finset.subset_univ _)]
    refine ⟨?_, fun S _ => Finset.mem_image_of_mem _ htr⟩
    rw [hj]
    exact hr t htr

omit [LinearOrder V] [DecidableEq D] in
/-- Compatibility is reflected by `Option.map` with an injective function. -/
private theorem compat_option_map {o₁ o₂ : Option V} {φ : V → D}
    (hφ : Function.Injective φ) :
    (o₁.map φ = none ∨ o₂.map φ = none ∨ o₁.map φ = o₂.map φ) →
    (o₁ = none ∨ o₂ = none ∨ o₁ = o₂) := by
  intro h
  rcases h with h | h | h
  · cases o₁ with
    | none => exact Or.inl rfl
    | some x => simp at h
  · cases o₂ with
    | none => exact Or.inr (Or.inl rfl)
    | some y => simp at h
  · cases o₁ with
    | none => exact Or.inl rfl
    | some x =>
      cases o₂ with
      | none => exact Or.inr (Or.inl rfl)
      | some y =>
        simp only [Option.map_some, Option.some.injEq] at h
        exact Or.inr (Or.inr (congrArg some (hφ h)))

omit [Fintype A] [DecidableEq A] [LinearOrder V] [DecidableEq D] in
/-- Compatibility is preserved by pointwise `Option.map`. -/
private theorem compat_map_of_compat {t u : Tuple A V} {φ : V → D}
    (h : Tuple.Compatible t u) :
    Tuple.Compatible (fun a => (t a).map φ) (fun a => (u a).map φ) := by
  intro a
  rcases h a with h | h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))

omit [Fintype A] [DecidableEq A] [LinearOrder V] [DecidableEq D] in
/-- Pointwise `Option.map` commutes with tuple merge. -/
private theorem merge_map {t u : Tuple A V} {φ : V → D} :
    (fun a => ((Tuple.merge t u a)).map φ) =
      Tuple.merge (fun a => (t a).map φ) (fun a => (u a).map φ) := by
  funext a
  change ((t a).or (u a)).map φ = ((t a).map φ).or ((u a).map φ)
  cases (t a) <;> cases (u a) <;> rfl

/-- Pointwise `Option.map` commutes with projection. -/
private theorem image_project {S : Finset A} {s : Finset (Tuple A V)} {φ : V → D} :
    (project S s).image (fun t a => (t a).map φ) =
      project S (s.image (fun t a => (t a).map φ)) := by
  simp only [project, Finset.image_image]
  have hfun : (fun t a => (t a).map φ) ∘ Tuple.restrict S =
      Tuple.restrict S ∘ (fun t a => (t a).map φ) := by
    funext t a
    by_cases ha : a ∈ S <;> simp [ha, Tuple.restrict_apply, Function.comp_apply]
  rw [hfun]

omit [DecidableEq A] in
/-- Pointwise `Option.map` with an injective function commutes with join. -/
private theorem image_join {r s : Finset (Tuple A V)} {φ : V → D}
    (hφ : Function.Injective φ) :
    (join r s).image (fun t a => (t a).map φ) =
      join (r.image (fun t a => (t a).map φ)) (s.image (fun t a => (t a).map φ)) := by
  ext t
  constructor
  · intro ht
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨u, hu, v, hv, hcomp, rfl⟩ := mem_join.mp hw
    rw [mem_join]
    refine ⟨_, Finset.mem_image_of_mem _ hu, _, Finset.mem_image_of_mem _ hv,
      compat_map_of_compat hcomp, merge_map.symm⟩
  · intro ht
    obtain ⟨u', hu', v', hv', hcomp, rfl⟩ := mem_join.mp ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    rw [Finset.mem_image]
    refine ⟨Tuple.merge u v, mem_join.mpr ⟨u, hu, v, hv, ?_, rfl⟩, merge_map⟩
    intro a
    exact compat_option_map hφ (hcomp a)

/-- Pointwise `Option.map` with an injective function commutes with joins of projections. -/
private theorem image_joinProjections {l : List (Finset A)} {s : Finset (Tuple A V)}
    {φ : V → D} (hφ : Function.Injective φ) :
    (joinProjections l s).image (fun t a => (t a).map φ) =
      joinProjections l (s.image (fun t a => (t a).map φ)) := by
  induction l with
  | nil =>
    change (joinUnit V).image (fun t a => (t a).map φ) = joinUnit D
    simp only [joinUnit, Finset.image_singleton]
    congr 1
  | cons S l ih =>
    rw [joinProjections_cons, image_join hφ, image_project, ih]
    exact (joinProjections_cons S l _).symm

/-- **Implication of a join dependency by the chase.** Over a finite attribute type `A` with
decidable equality, linearly ordered variables `V` and values `D` with decidable equality, with
an embedding `e : V ↪ D`, let `F` be a finite set of functional dependencies and `J` a finite
set of join dependencies, let every join dependency of `J` and the join dependency `j` be over
`A` (`IsOver Finset.univ`), and let the distinguished variables `x` and the nondistinguished
variables `y` be pairwise distinct (the map `Sum.elim x (fun p => y p.1 p.2)` is injective). For
every terminal tableau query `q` reached from `jdTableau j hj x y` by finitely many chase steps
for `F` and `J`, `F` and `J` imply `j` over `A` with values in `D` if and only if the summary of
`q` is one of its rows. -/
theorem impliesJD_iff_summary_mem (e : V ↪ D) (hJ : ∀ j' ∈ J, j'.IsOver Finset.univ)
    {j : JD A} (hj : j.IsOver Finset.univ) {x : A → V} {y : Fin j.schemes.length → A → V}
    (hxy : Function.Injective (Sum.elim x fun p : Fin j.schemes.length × A => y p.1 p.2))
    {q : TableauQuery A V A}
    (hq : Relation.ReflTransGen (ChaseStep F J) (jdTableau j hj x y) q)
    (ht : IsTerminal F J q) : ImpliesJD D Finset.univ F J j ↔ q.summary ∈ q.rows := by
  constructor
  · intro himp
    obtain ⟨-, -, hmain⟩ := himp
    have hSat : q.Satisfies F J := (isTerminal_iff_satisfies hJ q).mp ht
    set r : Finset (Tuple A D) := q.rows.image (valuate (⇑e : V → D)) with hr_def
    have hr : IsOver Finset.univ r := by
      rw [hr_def]
      intro t ht
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
      intro b
      simp [TableauQuery.valuate]
    have hF : SatisfiesOn F Finset.univ r := by
      have hSatV : Satisfies (↑q.rows : Set (A → V)) F := hSat.1
      intro X _ Y _ hXY t₁ ht₁ t₂ ht₂ hagree a ha
      rw [Finset.mem_coe, hr_def] at ht₁ ht₂
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp ht₂
      have hagV : ∀ b ∈ X, u₁ b = u₂ b := fun b hb => by
        have h := hagree b hb
        simp only [TableauQuery.valuate, Option.some.injEq] at h
        exact e.injective h
      have huv := Derives.sound hSatV hXY u₁ (Finset.mem_coe.mpr hu₁) u₂
        (Finset.mem_coe.mpr hu₂) hagV a ha
      simp [TableauQuery.valuate, huv]
    have hJr : ∀ j' ∈ J, j'.HoldsIn r := by
      intro j' hj'
      have hsat : joinProjections j'.schemes (q.rows.image (valuate id)) =
          q.rows.image (valuate id) := hSat.2 j' hj'
      have himg := congrArg (Finset.image (fun t a => (t a).map ⇑e)) hsat
      rw [image_joinProjections e.injective] at himg
      have hbase : (q.rows.image (valuate id)).image (fun t a => (t a).map ⇑e) = r := by
        rw [hr_def, Finset.image_image]
        congr 1
      rw [hbase] at himg
      exact himg
    have hmainJ := hmain r hr hF hJr
    have hmemAns : valuate ⇑e q.summary ∈ q.answers r := by
      rw [hr_def]
      exact ⟨⇑e, fun u hu => Finset.mem_image_of_mem _ hu, rfl⟩
    have hans := answers_eq_of_reflTransGen hq hr hF hJr
    rw [hans] at hmemAns
    obtain ⟨ν', hrows', hsum⟩ := hmemAns
    have hsum' : valuate ⇑e q.summary = valuate ν' x := hsum
    have hjoin : valuate ν' x ∈ joinProjections j.schemes r := by
      rw [mem_joinProjections hr j.schemes (fun S _ => Finset.subset_univ _)]
      refine ⟨?_, ?_⟩
      · rw [hj]
        intro b
        simp [TableauQuery.valuate]
      · intro S hS
        obtain ⟨n, hn, heq⟩ := List.mem_iff_getElem.mp hS
        set i : Fin j.schemes.length := ⟨n, hn⟩
        have hidx : j.schemes[i] = S := by
          have h1 : j.schemes[i] = j.schemes[n]'hn := rfl
          rw [h1, heq]
        rw [← hidx]
        have hrow : ((fun i b => if b ∈ j.schemes[i] then x b else y i b) i) ∈
            (jdTableau j hj x y).rows :=
          Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hrowmem := hrows' _ hrow
        rw [← valuate_jdRow_restrict x y ν' i]
        exact Finset.mem_image_of_mem _ hrowmem
    have hmainJ' : valuate ν' x ∈ r := by
      have h2 : joinProjections j.schemes r = r := hmainJ
      rw [h2] at hjoin
      exact hjoin
    rw [hr_def] at hmainJ'
    obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hmainJ'
    have hvinj : w = q.summary := by
      have hEq : valuate ⇑e w = valuate ⇑e q.summary := by rw [hweq, ← hsum']
      funext b
      have hb := congrFun hEq b
      simp only [TableauQuery.valuate, Option.some.injEq] at hb
      exact e.injective hb
    rwa [hvinj] at hw
  · intro hmem
    exact impliesJD_of_summary_mem hJ hj hxy hq hmem

/-! ### The lossless-join test -/

/-- **Lossless decompositions are implied join dependencies.** For a finite attribute type `A`
with decidable equality, values `D` with decidable equality, a finite set `F` of functional
dependencies and a list `l` of schemes covering `A` (`(⟨l⟩ : JD A).IsOver Finset.univ`), the
decomposition into `l` is lossless for `F` with values in `D` if and only if `F` alone implies
the join dependency `⋈[l]` over `A`. -/
theorem losslessDecomposition_iff_impliesJD {l : List (Finset A)}
    (hl : (⟨l⟩ : JD A).IsOver Finset.univ) :
    LosslessDecomposition D F l ↔ ImpliesJD D Finset.univ F ∅ ⟨l⟩ := by
  constructor
  · intro h
    exact ⟨by simp, hl, fun r hr hF _ => h r hr hF⟩
  · rintro ⟨-, -, h⟩
    intro r hr hF
    exact h r hr hF (by simp)

/-- **Binary losslessness agrees with `LosslessJoin`.** For a finite attribute type `A` with
decidable equality, values `D` with decidable equality, a finite set `F` of functional
dependencies and schemes `R₁`, `R₂` with `R₁ ∪ R₂ = Finset.univ`, the decomposition into the
list `[R₁, R₂]` is lossless for `F` with values in `D` if and only if the binary decomposition
is lossless in the sense of `LosslessJoin`. -/
theorem losslessDecomposition_pair_iff {R₁ R₂ : Finset A} (h : R₁ ∪ R₂ = Finset.univ) :
    LosslessDecomposition D F [R₁, R₂] ↔ LosslessJoin D F R₁ R₂ := by
  simp only [LosslessDecomposition, LosslessJoin, h, joinProjections, List.foldr_cons,
    List.foldr_nil, join_joinUnit]

/-- **The lossless-join tableau test.** Over a finite attribute type `A` with decidable equality,
linearly ordered variables `V` and values `D` with decidable equality, with an embedding
`e : V ↪ D`, let `F` be a finite set of functional dependencies, let the list `l` of schemes
cover `A` and let the distinguished variables `x` and the nondistinguished variables `y` be
pairwise distinct (the map `Sum.elim x (fun p => y p.1 p.2)` is injective). For every terminal
tableau query `q` reached from `jdTableau ⟨l⟩ hl x y` by finitely many chase steps for `F` (and
no join dependencies), the decomposition into `l` is lossless for `F` with values in `D` if and
only if the summary of `q`, the row of distinguished variables, is one of its rows. -/
theorem losslessDecomposition_iff_summary_mem (e : V ↪ D) {l : List (Finset A)}
    (hl : (⟨l⟩ : JD A).IsOver Finset.univ) {x : A → V} {y : Fin l.length → A → V}
    (hxy : Function.Injective (Sum.elim x fun p : Fin l.length × A => y p.1 p.2))
    {q : TableauQuery A V A}
    (hq : Relation.ReflTransGen (ChaseStep F ∅) (jdTableau ⟨l⟩ hl x y) q)
    (ht : IsTerminal F ∅ q) : LosslessDecomposition D F l ↔ q.summary ∈ q.rows := by
  exact (losslessDecomposition_iff_impliesJD hl).trans
    (impliesJD_iff_summary_mem e (by simp) hl hxy hq ht)

/-! ### The chase test for a functional dependency -/

/-- The two-row tableau for the functional dependency from `X` to `{a}` on a finite attribute
 type. The rows share their label at each attribute in `X` and use separate fresh labels at every
 other attribute. The summary records the two entries at `a`. -/
def fdTableau (e : (A ⊕ A) ↪ V) (X : Finset A) (a : A) : TableauQuery A V (Fin 2) := by
  let u : A → V := fun b => e (Sum.inl b)
  let v : A → V := fun b => if b ∈ X then e (Sum.inl b) else e (Sum.inr b)
  refine ⟨{u, v}, fun i => if i = 0 then u a else v a, ?_⟩
  intro i
  by_cases hi : i = 0
  · exact ⟨u, by simp, a, by simp [hi]⟩
  · exact ⟨v, by simp, a, by simp [hi]⟩

omit [Fintype A] in
private theorem fdColumn_cover {l : List (Finset A)} {a : A} (ha : a ∈ schemaUnion l) :
    ∃ S ∈ l, a ∈ S := by
  induction l with
  | nil => simp [schemaUnion] at ha
  | cons S l ih =>
    simp only [schemaUnion, List.foldr_cons, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact ⟨S, List.mem_cons_self, ha⟩
    · obtain ⟨T, hT, haT⟩ := ih ha
      exact ⟨T, List.mem_cons_of_mem _ hT, haT⟩

omit [DecidableEq A] in
private theorem fdColumn_map (a : A) (q : TableauQuery A V (Fin 2)) (θ : V → V)
    (h : q.rows.image (fun u => u a) = {q.summary 0, q.summary 1}) :
    (q.map θ).rows.image (fun u => u a) = {(q.map θ).summary 0, (q.map θ).summary 1} := by
  calc
    (q.map θ).rows.image (fun u => u a) = (q.rows.image (fun u => u a)).image θ := by
      simp only [TableauQuery.map, Finset.image_image, Function.comp_def]
    _ = {(q.map θ).summary 0, (q.map θ).summary 1} := by
      rw [h]
      simp only [Finset.image_insert, Finset.image_singleton, TableauQuery.map, Function.comp_def]

omit [DecidableEq A] in
private theorem fdColumn_add (a : A) (q : TableauQuery A V (Fin 2)) (u : A → V)
    (hu : u a ∈ q.rows.image (fun w => w a))
    (h : q.rows.image (fun w => w a) = {q.summary 0, q.summary 1}) :
    (q.addRow u).rows.image (fun w => w a) =
      {(q.addRow u).summary 0, (q.addRow u).summary 1} := by
  change (insert u q.rows).image (fun w => w a) = {q.summary 0, q.summary 1}
  rw [Finset.image_insert, Finset.insert_eq_of_mem hu, h]

private theorem fdColumn_eq_summary (e : (A ⊕ A) ↪ V) (X : Finset A) (a : A)
    (hJ : ∀ j ∈ J, j.IsOver Finset.univ) {q : TableauQuery A V (Fin 2)}
    (hq : Relation.ReflTransGen (ChaseStep F J) (fdTableau e X a) q) :
    q.rows.image (fun u => u a) = {q.summary 0, q.summary 1} := by
  induction hq with
  | refl =>
    let u : A → V := fun b => e (Sum.inl b)
    let v : A → V := fun b => if b ∈ X then e (Sum.inl b) else e (Sum.inr b)
    change ({u, v} : Finset (A → V)).image (fun w => w a) = {u a, v a}
    simp only [Finset.image_insert, Finset.image_singleton]
  | tail _ step ih =>
    cases step with
    | fd _ _ _ _ _ _ => exact fdColumn_map a _ _ ih
    | @jd j u hj _ hcov =>
      apply fdColumn_add a _ u _ ih
      have ha : a ∈ schemaUnion j.schemes := by
        have hcover : schemaUnion j.schemes = Finset.univ := hJ j hj
        rw [hcover]
        exact Finset.mem_univ a
      obtain ⟨S, hS, haS⟩ := fdColumn_cover ha
      obtain ⟨w, hw, hag⟩ := hcov S hS
      exact Finset.mem_image.mpr ⟨w, hw, hag a haS⟩

/-- **The chase test for functional dependency implication.** Let the attribute type be finite,
 let `V` be the linearly ordered value type, and let `e` supply two fresh labels per attribute.
 Suppose every join dependency of `J` covers the full schema. Then `F` and `J` imply `X → {a}`
 if and only if column `a` has exactly one value in any reachable terminal tableau for that
 dependency. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*,
 Theorem 8.4.12(a), p. 181; the case `a ∈ X` is derived here. -/
theorem impliesFD_iff_column_card_eq_one (e : (A ⊕ A) ↪ V) (X : Finset A) (a : A)
    (hJ : ∀ j ∈ J, j.IsOver Finset.univ) {q : TableauQuery A V (Fin 2)}
    (hq : Relation.ReflTransGen (ChaseStep F J) (fdTableau e X a) q) (ht : IsTerminal F J q) :
    ImpliesFD V Finset.univ F J ⟨X, {a}⟩ ↔ (q.rows.image (fun u => u a)).card = 1 := by
  have hcol : (q.rows.image (fun u => u a)).card = 1 ↔ q.summary 0 = q.summary 1 := by
    rw [fdColumn_eq_summary e X a hJ hq]
    constructor
    · intro hc
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
      have h0 : q.summary 0 ∈ ({q.summary 0, q.summary 1} : Finset V) := by simp
      have h1 : q.summary 1 ∈ ({q.summary 0, q.summary 1} : Finset V) := by simp
      rw [hz] at h0 h1
      exact (Finset.mem_singleton.mp h0).trans (Finset.mem_singleton.mp h1).symm
    · intro h
      simp [h]
  let left : A → V := fun b => e (Sum.inl b)
  let right : A → V := fun b => if b ∈ X then e (Sum.inl b) else e (Sum.inr b)
  have hrows : (fdTableau e X a).rows = {left, right} := rfl
  have hleft : left ∈ (fdTableau e X a).rows := by simp [hrows]
  have hright : right ∈ (fdTableau e X a).rows := by simp [hrows]
  refine Iff.trans ?_ hcol.symm
  constructor
  · rintro ⟨-, -, -, himp⟩
    have hsat := (isTerminal_iff_satisfies hJ q).mp ht
    let r := q.rows.image (valuate (id : V → V))
    have hr : IsOver Finset.univ r := by
      intro t htr
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp htr
      intro b
      simp [valuate]
    have hF : SatisfiesOn F Finset.univ r := by
      intro X' _ Y' _ hXY t htVal u huVal hag b hb
      rw [Finset.mem_coe] at htVal huVal
      obtain ⟨t', htRow, rfl⟩ :
          ∃ w : A → V, w ∈ q.rows ∧ valuate (id : V → V) w = t :=
        Finset.mem_image.mp htVal
      obtain ⟨u', huRow, rfl⟩ :
          ∃ w : A → V, w ∈ q.rows ∧ valuate (id : V → V) w = u :=
        Finset.mem_image.mp huVal
      have htu : ∀ c ∈ X', t' c = u' c := by
        intro c hc
        simpa only [valuate, id_eq, Option.some.injEq] using hag c hc
      have hval := Derives.sound hsat.1 hXY t' (Finset.mem_coe.mpr htRow) u'
        (Finset.mem_coe.mpr huRow) htu b hb
      simp [valuate, hval]
    have hJr : ∀ j ∈ J, j.HoldsIn r := hsat.2
    have hanswer : valuate (id : V → V) q.summary ∈ q.answers r :=
      ⟨id, fun w hw => Finset.mem_image_of_mem _ hw, rfl⟩
    rw [answers_eq_of_reflTransGen hq hr hF hJr] at hanswer
    obtain ⟨ν, hν, hsum⟩ := hanswer
    have hagree : ∀ b ∈ X, valuate ν left b = valuate ν right b := by
      intro b hb
      simp [valuate, left, right, hb]
    have ha := himp r hr hF hJr _ (Finset.mem_coe.mpr (hν left hleft)) _
      (Finset.mem_coe.mpr (hν right hright)) hagree a (Finset.mem_singleton_self a)
    have h0 := congrFun hsum 0
    have h1 := congrFun hsum 1
    change some (q.summary 0) = some (ν (left a)) at h0
    change some (q.summary 1) = some (ν (right a)) at h1
    exact Option.some.inj (h0.trans (ha.trans h1.symm))
  · intro hsummary
    refine ⟨hJ, Finset.subset_univ _, Finset.subset_univ _, ?_⟩
    intro r hr hF hJr t ht' u hu' hag b hb
    have hba : b = a := Finset.mem_singleton.mp hb
    subst b
    classical
    choose f hf using fun c =>
      Option.isSome_iff_exists.mp ((hr t (Finset.mem_coe.mp ht') c).2 (Finset.mem_univ c))
    choose g hg using fun c =>
      Option.isSome_iff_exists.mp ((hr u (Finset.mem_coe.mp hu') c).2 (Finset.mem_univ c))
    let values : A ⊕ A → V := Sum.elim f g
    let ν (v : V) : V :=
      if h : ∃ x : A ⊕ A, e x = v then values (Classical.choose h) else e (Sum.inl a)
    have hν (x : A ⊕ A) : ν (e x) = values x := by
      have hex : ∃ z : A ⊕ A, e z = e x := ⟨x, rfl⟩
      change (if h : ∃ z : A ⊕ A, e z = e x then values (Classical.choose h)
        else e (Sum.inl a)) = values x
      rw [dite_eq_left hex]
      exact congrArg values (e.injective (Classical.choose_spec hex))
    have hνl : valuate ν left = t := by
      funext c
      change some (ν (e (Sum.inl c))) = t c
      rw [hν]
      exact (hf c).symm
    have hνr : valuate ν right = u := by
      funext c
      by_cases hc : c ∈ X
      · change some (ν (if c ∈ X then e (Sum.inl c) else e (Sum.inr c))) = u c
        rw [ite_eq_left hc, hν]
        exact (hf c).symm.trans (hag c hc)
      · change some (ν (if c ∈ X then e (Sum.inl c) else e (Sum.inr c))) = u c
        rw [ite_eq_right hc, hν]
        exact (hg c).symm
    have hanswer : valuate ν (fdTableau e X a).summary ∈ (fdTableau e X a).answers r := by
      refine ⟨ν, ?_, rfl⟩
      intro w hw
      rw [hrows] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rw [hνl]
        exact Finset.mem_coe.mp ht'
      · rw [hνr]
        exact Finset.mem_coe.mp hu'
    rw [← answers_eq_of_reflTransGen hq hr hF hJr] at hanswer
    obtain ⟨μ, -, hsum⟩ := hanswer
    have h0 := congrFun hsum 0
    have h1 := congrFun hsum 1
    change valuate ν left a = some (μ (q.summary 0)) at h0
    change valuate ν right a = some (μ (q.summary 1)) at h1
    rw [hνl] at h0
    rw [hνr] at h1
    rw [hsummary] at h0
    exact h0.trans h1.symm

end Cslib.Databases.TableauChase
