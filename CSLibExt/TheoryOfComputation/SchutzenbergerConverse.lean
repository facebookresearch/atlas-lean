/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.Congruences.Varieties
public import Cslib.Computability.Languages.RegularLanguage

/-!
# Schützenberger's theorem, converse direction

Languages over finite alphabets recognized by finite aperiodic monoids are star-free.
The proof uses local divisors and uniquely delimited blocks, with induction on monoid
cardinality and alphabet size. Applying it to the syntactic recognizer proves the converse.

Source: Schützenberger, "On finite monoids having only trivial subgroups",
Information and Control 8 (1965), 190-194.
Source: Pin, "Mathematical Foundations of Automata Theory", Chapter X, Theorem X.2.1.
Proof method: Kufleitner, "Star-Free Languages and Local Divisors",
DCFS 2014, LNCS 8614, 23-28.
-/

@[expose] public section

namespace Cslib.Language.SchutzenbergerConverseWanted

open scoped Computability

private theorem starFree_univ {Symbol : Type} :
    IsStarFree (⊤ : Language Symbol) := by
  have heq : (⊤ : Language Symbol) = (0 : Language Symbol)ᶜ := by
    ext w
    change True ↔ ¬ False
    simp
  exact heq.symm ▸ (IsStarFree.empty (Symbol := Symbol)).compl

private theorem starFree_finsetUnion {Symbol I : Type} (s : Finset I)
    (K : I → Language Symbol) (hK : ∀ i ∈ s, IsStarFree (K i)) :
    IsStarFree {w | ∃ i ∈ s, w ∈ K i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (0 : Language Symbol) = {w | ∃ i ∈ (∅ : Finset I), w ∈ K i} := by
      ext w
      change False ↔ ∃ i ∈ (∅ : Finset I), w ∈ K i
      simp
    exact heq ▸ IsStarFree.empty
  | @insert i s hi ih =>
    have h := IsStarFree.union (hK i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hK j (Finset.mem_insert_of_mem hj)))
    let U : Language Symbol := {w | ∃ j ∈ s, w ∈ K j}
    have heq : K i + U = {w | ∃ j ∈ insert i s, w ∈ K j} := by
      ext w
      change (w ∈ K i ∨ ∃ j ∈ s, w ∈ K j) ↔ ∃ j ∈ insert i s, w ∈ K j
      simp
    exact heq ▸ h

private theorem starFree_one {Symbol : Type} [Finite Symbol] :
    IsStarFree (1 : Language Symbol) := by
  classical
  let _ : Fintype Symbol := Fintype.ofFinite Symbol
  have hs := starFree_finsetUnion (Finset.univ : Finset Symbol)
    (fun a ↦ ({[a]} : Language Symbol)) (fun a _ ↦ IsStarFree.singleton a)
  have hn := (IsStarFree.concat hs starFree_univ).compl
  let C : Language Symbol :=
    {w | ∃ i ∈ (Finset.univ : Finset Symbol), w ∈ ({[i]} : Language Symbol)}
  have heq : (1 : Language Symbol) = (C * ⊤)ᶜ := by
    ext w
    change w = [] ↔ ¬ ∃ u, (∃ i ∈ (Finset.univ : Finset Symbol), u = [i]) ∧
      ∃ v, True ∧ u ++ v = w
    cases w with
    | nil => simp
    | cons a w =>
      constructor
      · intro h
        contradiction
      · intro h
        exact (h ⟨[a], ⟨a, Finset.mem_univ a, rfl⟩, w, trivial, rfl⟩).elim
  exact heq.symm ▸ hn

private theorem rightInverse_eq_one {M : Type} [Monoid M] (hM : IsAperiodic M)
    {x y : M} (hxy : x * y = 1) : x = 1 := by
  obtain ⟨n, hn⟩ := hM x
  have hp : ∀ k : ℕ, x ^ k * y ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc x y, hxy, one_mul, ih]
  calc
    x = x * (x ^ n * y ^ n) := by rw [hp, mul_one]
    _ = x ^ (n + 1) * y ^ n := by rw [← mul_assoc, ← pow_succ']
    _ = 1 := by rw [hn, hp]

private def localSubmonoid {M : Type} [Monoid M] (c : M) : Submonoid M where
  carrier := {x | ∃ y, c * x = y * c}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro x z ⟨y, hy⟩ ⟨t, ht⟩
    exact ⟨y * t, by rw [← mul_assoc, hy, mul_assoc, ht, ← mul_assoc]⟩

private def localCon {M : Type} [Monoid M] (c : M) : Con (localSubmonoid c) where
  r x y := c * (x : M) = c * (y : M)
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h k ↦ h.trans k⟩
  mul' := by
    intro w x y z hw hy
    obtain ⟨t, ht⟩ := w.property
    change c * ((w : M) * (y : M)) = c * ((x : M) * (z : M))
    calc
      c * ((w : M) * (y : M)) = (c * (w : M)) * (y : M) := (mul_assoc ..).symm
      _ = (t * c) * (y : M) := by rw [ht]
      _ = (t * c) * (z : M) := by rw [mul_assoc, hy, ← mul_assoc]
      _ = (c * (x : M)) * (z : M) := by rw [← ht, hw]
      _ = c * ((x : M) * (z : M)) := mul_assoc ..

private abbrev LocalDivisor {M : Type} [Monoid M] (c : M) :=
  (localCon c).Quotient

private theorem localDivisor_aperiodic {M : Type} [Monoid M]
    (hM : IsAperiodic M) (c : M) : IsAperiodic (LocalDivisor c) :=
  (hM.submonoid (localSubmonoid c)).of_surjective (localCon c).mk'
    (localCon c).mk'_surjective

private def localValue {M : Type} [Monoid M] (c : M) : LocalDivisor c → M :=
  fun q ↦ (localCon c).liftOn q (fun x ↦ c * (x : M)) (fun _ _ h ↦ h)

private theorem localValue_injective {M : Type} [Monoid M] (c : M) :
    Function.Injective (localValue c) := by
  intro x y
  induction x using Con.induction_on with
  | H x =>
    induction y using Con.induction_on with
    | H y =>
      intro h
      exact (localCon c).eq.mpr h

private theorem localDivisor_card_lt {M : Type} [Monoid M] [Finite M]
    (hM : IsAperiodic M) (c : M) (hc : c ≠ 1) :
    Nat.card (LocalDivisor c) < Nat.card M := by
  have hinj := localValue_injective c
  have hn : ¬ Function.Surjective (localValue c) := by
    intro hs
    obtain ⟨q, hq⟩ := hs 1
    induction q using Con.induction_on with
    | H x => exact hc (rightInverse_eq_one hM hq)
  have hle := Nat.card_le_card_of_injective _ hinj
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact hn (hinj.bijective_of_nat_card_le heq.ge).surjective

private theorem starFree_inter {Symbol : Type} {K L : Language Symbol}
    (hK : IsStarFree K) (hL : IsStarFree L) : IsStarFree (K ⊓ L) := by
  have heq : (Kᶜ + Lᶜ)ᶜ = K ⊓ L := by
    ext w
    change ¬ (w ∉ K ∨ w ∉ L) ↔ w ∈ K ∧ w ∈ L
    tauto
  exact heq ▸ (hK.compl.union hL.compl).compl

private def blockEncode {Symbol : Type} (a : Symbol) (us : List (List Symbol)) :
    List Symbol :=
  (us.map (fun u ↦ a :: u)).flatten

private theorem blockEncode_append {Symbol : Type} (a : Symbol)
    (us vs : List (List Symbol)) :
    blockEncode a (us ++ vs) = blockEncode a us ++ blockEncode a vs := by
  simp [blockEncode]

private theorem blockEncode_intercalate {Symbol : Type} (a : Symbol)
    (us : List (List Symbol)) : blockEncode a us = [a].intercalate ([] :: us) := by
  induction us with
  | nil => simp [blockEncode]
  | cons u us ih =>
    cases us with
    | nil => simp [blockEncode]
    | cons v vs =>
      simpa [blockEncode, List.intercalate_cons_cons, List.append_assoc] using
        congrArg (fun w ↦ a :: (u ++ w)) ih

private theorem blockEncode_injective {Symbol : Type} (a : Symbol)
    {us vs : List (List Symbol)} (hu : ∀ u ∈ us, a ∉ u) (hv : ∀ v ∈ vs, a ∉ v)
    (heq : blockEncode a us = blockEncode a vs) : us = vs := by
  classical
  have hsplit (ws : List (List Symbol)) (hw : ∀ w ∈ ws, a ∉ w) :
      (blockEncode a ws).splitOn a = [] :: ws := by
    rw [blockEncode_intercalate]
    apply List.splitOn_intercalate
    · simpa using hw
    · simp
  have h := congrArg (fun w ↦ w.splitOn a) heq
  rw [hsplit us hu, hsplit vs hv] at h
  exact List.cons.inj h |>.2

private def blockLift {Symbol I : Type} (a : Symbol) (B : Language Symbol)
    (f : List Symbol → I) (K : Language I) : Language Symbol :=
  {w | ∃ us : List (List Symbol), (∀ u ∈ us, u ∈ B) ∧
    blockEncode a us = w ∧ us.map f ∈ K}

private def blockFiber {Symbol I : Type} (B : Language Symbol)
    (f : List Symbol → I) (i : I) : Language Symbol :=
  {u | u ∈ B ∧ f u = i}

private theorem starFree_blockLift {Symbol I : Type} (a : Symbol)
    (B : Language Symbol) (f : List Symbol → I)
    (hB : ∀ u ∈ B, a ∉ u)
    (hD : IsStarFree (blockLift a B f ⊤))
    (hF : ∀ i, IsStarFree (({[a]} : Language Symbol) * blockFiber B f i))
    {K : Language I} (hK : IsStarFree K) : IsStarFree (blockLift a B f K) := by
  classical
  induction hK with
  | empty =>
    have heq : (0 : Language Symbol) = blockLift a B f 0 := by
      ext w
      change False ↔ ∃ us, (∀ u ∈ us, u ∈ B) ∧ blockEncode a us = w ∧ False
      simp
    exact heq ▸ IsStarFree.empty
  | singleton i =>
    let F : Language Symbol := {u | u ∈ B ∧ f u = i}
    have heq : ({[a]} : Language Symbol) * F = blockLift a B f {[i]} := by
      ext w
      change (∃ p, p = [a] ∧ ∃ u, (u ∈ B ∧ f u = i) ∧ p ++ u = w) ↔
        ∃ us, (∀ u ∈ us, u ∈ B) ∧ blockEncode a us = w ∧ us.map f = [i]
      constructor
      · rintro ⟨p, rfl, u, ⟨hu, hf⟩, hw⟩
        exact ⟨[u], by simpa, by simpa [blockEncode] using hw, by simp [hf]⟩
      · rintro ⟨us, hu, hw, hm⟩
        cases us with
        | nil => simp at hm
        | cons u us =>
          have htail : us = [] := by simpa using (List.cons.inj hm).2
          subst us
          exact ⟨[a], rfl, u, ⟨hu u (by simp), (List.cons.inj hm).1⟩,
            by simpa [blockEncode] using hw⟩
    exact heq ▸ hF i
  | @compl K hK ih =>
    have heq : blockLift a B f ⊤ ⊓ (blockLift a B f K)ᶜ = blockLift a B f Kᶜ := by
      ext w
      change ((∃ us, (∀ u ∈ us, u ∈ B) ∧ blockEncode a us = w ∧ True) ∧
        ¬ ∃ us, (∀ u ∈ us, u ∈ B) ∧ blockEncode a us = w ∧ us.map f ∈ K) ↔
        ∃ us, (∀ u ∈ us, u ∈ B) ∧ blockEncode a us = w ∧ us.map f ∉ K
      constructor
      · rintro ⟨⟨us, hu, hw, _⟩, hn⟩
        exact ⟨us, hu, hw, fun hk ↦ hn ⟨us, hu, hw, hk⟩⟩
      · rintro ⟨us, hu, hw, hk⟩
        refine ⟨⟨us, hu, hw, trivial⟩, ?_⟩
        rintro ⟨vs, hv, hwv, hkv⟩
        have huv := blockEncode_injective a (fun u h ↦ hB u (hu u h))
          (fun v h ↦ hB v (hv v h)) (hw.trans hwv.symm)
        exact hk (huv ▸ hkv)
    exact heq ▸ starFree_inter hD ih.compl
  | @union K L hK hL ihK ihL =>
    have heq : blockLift a B f K + blockLift a B f L = blockLift a B f (K + L) := by
      ext w
      change ((∃ us, (∀ u ∈ us, u ∈ B) ∧ blockEncode a us = w ∧ us.map f ∈ K) ∨
        (∃ us, (∀ u ∈ us, u ∈ B) ∧ blockEncode a us = w ∧ us.map f ∈ L)) ↔
        ∃ us, (∀ u ∈ us, u ∈ B) ∧ blockEncode a us = w ∧
          (us.map f ∈ K ∨ us.map f ∈ L)
      aesop
    exact heq ▸ ihK.union ihL
  | @concat K L hK hL ihK ihL =>
    have heq : blockLift a B f K * blockLift a B f L = blockLift a B f (K * L) := by
      apply Language.ext
      intro w
      rw [Language.mem_mul]
      constructor
      · rintro ⟨x, ⟨us, hu, rfl, hk⟩, y, ⟨vs, hv, rfl, hl⟩, hw⟩
        refine ⟨us ++ vs, ?_, (blockEncode_append a us vs).trans hw, ?_⟩
        · intro u h
          exact (List.mem_append.mp h).elim (hu u) (hv u)
        · rw [List.map_append]
          exact Language.append_mem_mul hk hl
      · rintro ⟨us, hu, rfl, hm⟩
        obtain ⟨xs, hx, ys, hy, he⟩ := Language.mem_mul.mp hm
        obtain ⟨vs, ws, rfl, hvs, hws⟩ := List.map_eq_append_iff.mp he.symm
        refine ⟨blockEncode a vs, ⟨vs, ?_, rfl, hvs ▸ hx⟩,
          blockEncode a ws, ⟨ws, ?_, rfl, hws ▸ hy⟩, (blockEncode_append a vs ws).symm⟩
        · exact fun u h ↦ hu u (List.mem_append_left _ h)
        · exact fun u h ↦ hu u (List.mem_append_right _ h)
    exact heq ▸ ihK.concat ihL

private def allLetters {Symbol : Type} (s : Finset Symbol) : Language Symbol :=
  {w | ∀ b ∈ w, b ∈ s}

private theorem starFree_allLetters {Symbol : Type} [Finite Symbol] (s : Finset Symbol) :
    IsStarFree (allLetters s) := by
  classical
  let _ : Fintype Symbol := Fintype.ofFinite Symbol
  let C : Language Symbol := {w | ∃ b ∈ Finset.univ.filter (fun b ↦ b ∉ s), w = [b]}
  have hC : IsStarFree C := starFree_finsetUnion _
    (fun b ↦ ({[b]} : Language Symbol)) (fun b _ ↦ IsStarFree.singleton b)
  have heq : (⊤ * C * ⊤ : Language Symbol)ᶜ = allLetters s := by
    ext w
    change (¬ ∃ x, (∃ p, True ∧ ∃ q, (∃ b ∈ Finset.univ.filter (fun b ↦ b ∉ s),
      q = [b]) ∧ p ++ q = x) ∧ ∃ v, True ∧ x ++ v = w) ↔ ∀ b ∈ w, b ∈ s
    constructor
    · intro hn b hb
      by_contra hbs
      obtain ⟨p, v, hw⟩ := List.append_of_mem hb
      apply hn
      exact ⟨p ++ [b], ⟨p, trivial, [b], ⟨b, by simp [hbs], rfl⟩, rfl⟩,
        v, trivial, by simpa using hw.symm⟩
    · intro hw ⟨x, ⟨p, _, q, ⟨b, hb, hq⟩, hxq⟩, v, _, hx⟩
      have hbw : b ∈ w := by rw [← hx, ← hxq, hq]; simp
      exact (Finset.mem_filter.mp hb).2 (hw b hbw)
  exact heq ▸ ((starFree_univ.concat hC).concat starFree_univ).compl

private theorem splitOn_allLetters {Symbol : Type} [DecidableEq Symbol]
    (a : Symbol) (s : Finset Symbol) (w : List Symbol) (hw : w ∈ allLetters s) :
    ∀ u ∈ w.splitOn a, u ∈ allLetters (s.erase a) := by
  induction w with
  | nil =>
    intro u hu
    have heq : u = [] := by simpa using hu
    subst u
    intro b hb
    cases hb
  | cons b w ih =>
    have hb : b ∈ s := hw b (by simp)
    have ht : w ∈ allLetters s := fun c hc ↦ hw c (by simp [hc])
    have hi := ih ht
    rw [List.splitOn_cons_eq_ite_modifyHead]
    by_cases hba : b = a
    · subst b
      simp only [BEq.rfl, ↓reduceIte]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · intro c hc
        cases hc
      · exact hi v hv
    · obtain ⟨u, us, heq⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil a w)
      rw [heq] at hi ⊢
      simp only [beq_iff_eq, hba, ↓reduceIte, List.modifyHead_cons]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Finset.mem_erase.mpr ⟨hba, hb⟩
        · exact hi u (by simp) c hc
      · exact hi v (by simp [hv])

private theorem blockEncode_letters {Symbol : Type} [DecidableEq Symbol]
    (a : Symbol) (s : Finset Symbol)
    (ha : a ∈ s) (us : List (List Symbol))
    (hu : ∀ u ∈ us, u ∈ allLetters (s.erase a)) :
    blockEncode a us ∈ allLetters s := by
  intro b hb
  obtain ⟨v, hv, hb⟩ := List.mem_flatten.mp hb
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact Finset.mem_of_mem_erase (hu u hu' b hb)

private theorem blockEncode_splitOn {Symbol : Type} [DecidableEq Symbol]
    (a : Symbol) (w : List Symbol) (hw : w = [] ∨ ∃ v, w = a :: v) :
    blockEncode a (w.splitOn a).tail = w := by
  rcases hw with rfl | ⟨v, rfl⟩
  · simp [blockEncode]
  · rw [List.splitOn_cons_eq_ite_modifyHead]
    simp only [BEq.rfl, ↓reduceIte, List.tail_cons, blockEncode_intercalate]
    rw [List.intercalate_cons_of_ne_nil (List.splitOn_ne_nil a v),
      List.intercalate_splitOn]
    rfl

private theorem starFree_blockDomain {Symbol I : Type} [Finite Symbol] [DecidableEq Symbol]
    (a : Symbol) (s : Finset Symbol) (ha : a ∈ s) (f : List Symbol → I) :
    IsStarFree (blockLift a (allLetters (s.erase a)) f ⊤) := by
  classical
  have heq : (1 : Language Symbol) + ({[a]} : Language Symbol) * allLetters s =
      blockLift a (allLetters (s.erase a)) f ⊤ := by
    ext w
    change (w = [] ∨ ∃ x, x = [a] ∧ ∃ v, (∀ b ∈ v, b ∈ s) ∧ x ++ v = w) ↔
      ∃ us, (∀ u ∈ us, u ∈ allLetters (s.erase a)) ∧ blockEncode a us = w ∧ True
    constructor
    · intro hw
      have hw' : w = [] ∨ ∃ v, w = a :: v := by
        rcases hw with rfl | ⟨x, rfl, v, hv, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨v, rfl⟩
      have hs : w ∈ allLetters s := by
        rcases hw with rfl | ⟨x, rfl, v, hv, rfl⟩
        · intro b hb
          cases hb
        · intro b hb
          exact (List.mem_cons.mp hb).elim (fun h ↦ h ▸ ha) (hv b)
      exact ⟨(w.splitOn a).tail,
        fun u hu ↦ splitOn_allLetters a s w hs u (List.mem_of_mem_tail hu),
        blockEncode_splitOn a w hw', trivial⟩
    · rintro ⟨us, hu, rfl, _⟩
      cases us with
      | nil => exact Or.inl rfl
      | cons u us =>
        refine Or.inr ⟨[a], rfl, u ++ blockEncode a us, ?_, rfl⟩
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact Finset.mem_of_mem_erase (hu u (by simp) b hb)
        · exact blockEncode_letters a s ha us (fun v hv ↦ hu v (by simp [hv])) b hb
  exact heq ▸ starFree_one.union ((IsStarFree.singleton a).concat (starFree_allLetters s))

private def localGenerator {M : Type} [Monoid M] (c m : M) : LocalDivisor c :=
  (localCon c).mk' ⟨m * c, ⟨c * m, (mul_assoc c m c).symm⟩⟩

private def localMorphism {M : Type} [Monoid M] (c : M) :
    FreeMonoid M →* LocalDivisor c :=
  FreeMonoid.lift (localGenerator c)

private theorem localValue_one {M : Type} [Monoid M] (c : M) :
    localValue c 1 = c := by
  change c * 1 = c
  exact mul_one c

private theorem localValue_generator_mul {M : Type} [Monoid M] (c m : M)
    (q : LocalDivisor c) :
    localValue c (localGenerator c m * q) = c * m * localValue c q := by
  induction q using Con.induction_on with
  | H x =>
    change c * (m * c * (x : M)) = c * m * (c * (x : M))
    simp only [mul_assoc]

private theorem localValue_blocks {Symbol M : Type} [Monoid M]
    (f : FreeMonoid Symbol →* M) (a : Symbol) (us : List (List Symbol)) :
    localValue (f (FreeMonoid.of a))
      (localMorphism (f (FreeMonoid.of a)) (FreeMonoid.ofList
        (us.map (fun u ↦ f (FreeMonoid.ofList u))))) =
      f (FreeMonoid.ofList (blockEncode a us)) * f (FreeMonoid.of a) := by
  induction us with
  | nil => simp [blockEncode, localValue_one]
  | cons u us ih =>
    simp only [List.map_cons, FreeMonoid.ofList_cons, map_mul,
      localMorphism, FreeMonoid.lift_eval_of, localValue_generator_mul]
    rw [show localValue (f (FreeMonoid.of a))
      ((FreeMonoid.lift (localGenerator (f (FreeMonoid.of a))))
        (FreeMonoid.ofList (us.map (fun u ↦ f (FreeMonoid.ofList u))))) =
        f (FreeMonoid.ofList (blockEncode a us)) * f (FreeMonoid.of a) from ih]
    change f (FreeMonoid.of a) * f (FreeMonoid.ofList u) *
        (f (FreeMonoid.ofList (blockEncode a us)) * f (FreeMonoid.of a)) =
      f (FreeMonoid.ofList (a :: (u ++ blockEncode a us))) * f (FreeMonoid.of a)
    rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_append, map_mul, map_mul]
    simp only [mul_assoc]

private theorem firstLetter_split {Symbol : Type}
    (a : Symbol) (w : List Symbol) (ha : a ∈ w) :
    ∃ u v, a ∉ u ∧ w = u ++ a :: v := by
  classical
  induction w with
  | nil => cases ha
  | cons b w ih =>
    by_cases hba : b = a
    · subst b
      exact ⟨[], w, by simp, rfl⟩
    · have haw : a ∈ w := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
      obtain ⟨u, v, hu, hw⟩ := ih haw
      exact ⟨b :: u, v, by simp [Ne.symm hba, hu], by simp [hw]⟩

private theorem intercalate_blocks_last {Symbol : Type} (a : Symbol)
    (us : List (List Symbol)) (v : List Symbol) :
    a :: ([a].intercalate (us ++ [v])) = blockEncode a us ++ a :: v := by
  induction us with
  | nil => simp [blockEncode]
  | cons u us ih =>
    rw [List.cons_append, List.intercalate_cons_of_ne_nil (by simp)]
    simpa [blockEncode, List.append_assoc] using congrArg (fun w ↦ a :: (u ++ w)) ih

private theorem word_blocks {Symbol : Type} [DecidableEq Symbol]
    (a : Symbol) (s : Finset Symbol) (w : List Symbol)
    (hw : w ∈ allLetters s) (ha : a ∈ w) :
    ∃ u us v, u ∈ allLetters (s.erase a) ∧
      (∀ t ∈ us, t ∈ allLetters (s.erase a)) ∧ v ∈ allLetters (s.erase a) ∧
      w = u ++ blockEncode a us ++ a :: v := by
  obtain ⟨u, t, hu, rfl⟩ := firstLetter_split a w ha
  have ht : t ∈ allLetters s := fun b hb ↦ hw b (by simp [hb])
  have hb := splitOn_allLetters a s t ht
  obtain heq | ⟨us, v, heq⟩ := List.eq_nil_or_concat' (t.splitOn a)
  · exact ((List.splitOn_ne_nil a t) heq).elim
  refine ⟨u, us, v, ?_, ?_, ?_, ?_⟩
  · intro b hbu
    exact Finset.mem_erase.mpr ⟨fun hba ↦ hu (hba ▸ hbu), hw b (by simp [hbu])⟩
  · intro x hx
    exact hb x (by rw [heq]; simp [hx])
  · exact hb v (by rw [heq]; simp)
  · have h := List.intercalate_splitOn (xs := t) a
    rw [heq] at h
    rw [← h, intercalate_blocks_last, List.append_assoc]

private def fiber {Symbol M : Type} [Monoid M] (s : Finset Symbol)
    (f : FreeMonoid Symbol →* M) (m : M) : Language Symbol :=
  {w | w ∈ allLetters s ∧ f (FreeMonoid.ofList w) = m}

private def localLanguage {Symbol M : Type} [Fintype M] [Monoid M]
    [DecidableEq Symbol] (s : Finset Symbol) (f : FreeMonoid Symbol →* M)
    (a : Symbol) (q : LocalDivisor (f (FreeMonoid.of a))) : Language Symbol :=
  blockLift a (allLetters (s.erase a)) (fun u ↦ f (FreeMonoid.ofList u))
    (fiber Finset.univ (localMorphism (f (FreeMonoid.of a))) q)

private theorem localLanguage_value {Symbol M : Type} [Fintype M] [Monoid M]
    [DecidableEq Symbol] (s : Finset Symbol) (f : FreeMonoid Symbol →* M)
    (a : Symbol) (ha : a ∈ s) (q : LocalDivisor (f (FreeMonoid.of a)))
    {w : List Symbol} (hw : w ∈ localLanguage s f a q) :
    w ∈ allLetters s ∧ f (FreeMonoid.ofList w) * f (FreeMonoid.of a) =
      localValue (f (FreeMonoid.of a)) q := by
  obtain ⟨us, hu, rfl, _, hq⟩ := hw
  refine ⟨blockEncode_letters a s ha us hu, ?_⟩
  rw [← localValue_blocks, hq]

private def reconstructionTerm {Symbol M : Type} [Fintype M] [Monoid M]
    [DecidableEq Symbol] (s : Finset Symbol) (f : FreeMonoid Symbol →* M)
    (a : Symbol) (t : M × LocalDivisor (f (FreeMonoid.of a)) × M) : Language Symbol :=
  fiber (s.erase a) f t.1 * localLanguage s f a t.2.1 * {[a]} *
    fiber (s.erase a) f t.2.2

open scoped Classical in
private noncomputable def reconstructed {Symbol M : Type} [Fintype M] [Monoid M]
    (s : Finset Symbol) (f : FreeMonoid Symbol →* M) (a : Symbol) (m : M) :
    Language Symbol :=
  {w | ∃ t : M × LocalDivisor (f (FreeMonoid.of a)) × M,
    t.1 * localValue (f (FreeMonoid.of a)) t.2.1 * t.2.2 = m ∧
      w ∈ reconstructionTerm s f a t}

open scoped Classical in
private theorem fiber_reconstruction {Symbol M : Type} [Fintype M] [Monoid M]
    (s : Finset Symbol) (f : FreeMonoid Symbol →* M) (a : Symbol) (ha : a ∈ s)
    (m : M) : fiber s f m = fiber (s.erase a) f m + reconstructed s f a m := by
  classical
  apply Language.ext
  intro w
  change (w ∈ allLetters s ∧ f (FreeMonoid.ofList w) = m) ↔
    (w ∈ allLetters (s.erase a) ∧ f (FreeMonoid.ofList w) = m) ∨
      ∃ t : M × LocalDivisor (f (FreeMonoid.of a)) × M,
        t.1 * localValue (f (FreeMonoid.of a)) t.2.1 * t.2.2 = m ∧
          w ∈ reconstructionTerm s f a t
  constructor
  · rintro ⟨hs, hm⟩
    by_cases haw : a ∈ w
    · obtain ⟨u, us, v, hu, hus, hv, heq⟩ := word_blocks a s w hs haw
      let q := localMorphism (f (FreeMonoid.of a))
        (FreeMonoid.ofList (us.map (fun u ↦ f (FreeMonoid.ofList u))))
      refine Or.inr ⟨(f (FreeMonoid.ofList u), q, f (FreeMonoid.ofList v)), ?_, ?_⟩
      · dsimp only [Prod.fst, Prod.snd, q]
        rw [localValue_blocks]
        rw [heq] at hm
        simpa only [FreeMonoid.ofList_append, FreeMonoid.ofList_cons, map_mul,
          mul_assoc] using hm
      · have hmid : blockEncode a us ∈ localLanguage s f a q :=
          ⟨us, hus, rfl, (fun b _ ↦ Finset.mem_univ b), rfl⟩
        have hu' : u ∈ fiber (s.erase a) f (f (FreeMonoid.ofList u)) := ⟨hu, rfl⟩
        have hv' : v ∈ fiber (s.erase a) f (f (FreeMonoid.ofList v)) := ⟨hv, rfl⟩
        have ha' : [a] ∈ ({[a]} : Language Symbol) := rfl
        have hmem := Language.append_mem_mul
          (Language.append_mem_mul (Language.append_mem_mul hu' hmid) ha') hv'
        rw [heq]
        simpa only [reconstructionTerm, List.append_assoc, List.singleton_append] using hmem
    · exact Or.inl ⟨fun b hb ↦ Finset.mem_erase.mpr
        ⟨fun hba ↦ haw (hba ▸ hb), hs b hb⟩, hm⟩
  · intro hw
    rcases hw with ⟨hs, hm⟩ | ⟨t, ht, hmem⟩
    · exact ⟨fun b hb ↦ Finset.mem_of_mem_erase (hs b hb), hm⟩
    · obtain ⟨x, hx, v, hv, hw⟩ := Language.mem_mul.mp hmem
      obtain ⟨y, hy, z, hz, hxy⟩ := Language.mem_mul.mp hx
      obtain ⟨u, hu, e, he, hyu⟩ := Language.mem_mul.mp hy
      have hza : z = [a] := hz
      have hev := localLanguage_value s f a ha t.2.1 he
      refine ⟨?_, ?_⟩
      · intro b hb
        rw [← hw, ← hxy, ← hyu, hza] at hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with ((hb | hb) | hb) | hb
        · exact Finset.mem_of_mem_erase (hu.1 b hb)
        · exact hev.1 b hb
        · exact hb ▸ ha
        · exact Finset.mem_of_mem_erase (hv.1 b hb)
      · rw [← hw, ← hxy, ← hyu, hza, FreeMonoid.ofList_append,
          FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul, map_mul]
        change f (FreeMonoid.ofList u) * f (FreeMonoid.ofList e) * f (FreeMonoid.of a) *
          f (FreeMonoid.ofList v) = m
        rw [mul_assoc (f (FreeMonoid.ofList u)), hev.2, hu.2, hv.2]
        exact ht

open scoped Classical in
private theorem starFree_reconstructed {Symbol M : Type} [Fintype M] [Monoid M]
    (s : Finset Symbol) (f : FreeMonoid Symbol →* M) (a : Symbol) (m : M)
    (hF : ∀ t, IsStarFree (fiber (s.erase a) f t))
    (hK : ∀ q, IsStarFree (localLanguage s f a q)) :
    IsStarFree (reconstructed s f a m) := by
  classical
  let _ : Finite (LocalDivisor (f (FreeMonoid.of a))) :=
    Finite.of_injective _ (localValue_injective (f (FreeMonoid.of a)))
  let _ : Fintype (LocalDivisor (f (FreeMonoid.of a))) := Fintype.ofFinite _
  let K : (M × LocalDivisor (f (FreeMonoid.of a)) × M) → Language Symbol := fun t ↦
    if t.1 * localValue (f (FreeMonoid.of a)) t.2.1 * t.2.2 = m then
      reconstructionTerm s f a t else 0
  have hK' : ∀ t, IsStarFree (K t) := by
    intro t
    dsimp only [K]
    split
    · exact (((hF t.1).concat (hK t.2.1)).concat (IsStarFree.singleton a)).concat
        (hF t.2.2)
    · exact IsStarFree.empty
  have hU := starFree_finsetUnion Finset.univ K (fun t _ ↦ hK' t)
  have heq : ({w | ∃ t ∈ Finset.univ, w ∈ K t} : Language Symbol) =
      reconstructed s f a m := by
    ext w
    change (∃ t ∈ Finset.univ, w ∈ K t) ↔
      ∃ t, t.1 * localValue (f (FreeMonoid.of a)) t.2.1 * t.2.2 = m ∧
        w ∈ reconstructionTerm s f a t
    simp only [Finset.mem_univ, true_and]
    apply exists_congr
    intro t
    dsimp only [K]
    split <;> simp_all only [Language.notMem_zero, true_and, false_and]
  exact heq ▸ hU

private theorem starFree_fiber {Symbol M : Type} [Finite Symbol] [Monoid M] [Finite M]
    (s : Finset Symbol) (f : FreeMonoid Symbol →* M) (hM : IsAperiodic M) (m : M) :
    IsStarFree (fiber s f m) := by
  classical
  by_cases htriv : ∀ a ∈ s, f (FreeMonoid.of a) = 1
  · have hword : ∀ w : List Symbol, w ∈ allLetters s → f (FreeMonoid.ofList w) = 1 := by
      intro w
      induction w with
      | nil => intro _; exact f.map_one
      | cons a w ih =>
        intro hw
        rw [FreeMonoid.ofList_cons, map_mul, htriv a (hw a (by simp)),
          ih (fun b hb ↦ hw b (by simp [hb])), one_mul]
    by_cases hm : m = 1
    · have heq : fiber s f m = allLetters s := by
        ext w
        change (w ∈ allLetters s ∧ f (FreeMonoid.ofList w) = m) ↔ w ∈ allLetters s
        exact ⟨And.left, fun hw ↦ ⟨hw, (hword w hw).trans hm.symm⟩⟩
      exact heq.symm ▸ starFree_allLetters s
    · have heq : fiber s f m = (0 : Language Symbol) := by
        ext w
        change (w ∈ allLetters s ∧ f (FreeMonoid.ofList w) = m) ↔ False
        exact ⟨fun ⟨hw, hf⟩ ↦ hm (hf.symm.trans (hword w hw)), False.elim⟩
      exact heq.symm ▸ IsStarFree.empty
  · push Not at htriv
    obtain ⟨a, ha, hc⟩ := htriv
    let c := f (FreeMonoid.of a)
    let _ : Fintype M := Fintype.ofFinite M
    let _ : Finite (LocalDivisor c) := Finite.of_injective _ (localValue_injective c)
    let g := localMorphism c
    have hF : ∀ t, IsStarFree (fiber (s.erase a) f t) :=
      fun t ↦ starFree_fiber (s.erase a) f hM t
    have hQ : ∀ q, IsStarFree (fiber Finset.univ g q) :=
      fun q ↦ starFree_fiber Finset.univ g (localDivisor_aperiodic hM c) q
    have hK : ∀ q, IsStarFree (localLanguage s f a q) := by
      intro q
      apply starFree_blockLift a (allLetters (s.erase a))
        (fun u ↦ f (FreeMonoid.ofList u))
      · intro u hu hau
        exact (Finset.mem_erase.mp (hu a hau)).1 rfl
      · exact starFree_blockDomain a s ha _
      · intro i
        exact (IsStarFree.singleton a).concat (hF i)
      · exact hQ q
    rw [fiber_reconstruction s f a ha m]
    exact (hF m).union (starFree_reconstructed s f a m hF hK)
termination_by (Nat.card M, s.card)
decreasing_by
  all_goals
    classical
    first
    | exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem ha)
    | exact Prod.Lex.left _ _ (localDivisor_card_lt hM c hc)

private theorem starFree_finite_recognizer {Symbol M : Type} [Finite Symbol]
    [Monoid M] [Finite M] {L : Language Symbol} (f : FreeMonoid Symbol →* M)
    (A : Set M) (hrec : Recognizes L f A) (hM : IsAperiodic M) : IsStarFree L := by
  classical
  let _ : Fintype Symbol := Fintype.ofFinite Symbol
  let _ : Fintype M := Fintype.ofFinite M
  have hU := starFree_finsetUnion (Finset.univ.filter (fun m ↦ m ∈ A))
    (fiber Finset.univ f) (fun m _ ↦ starFree_fiber Finset.univ f hM m)
  have heq : L = {w | ∃ m ∈ Finset.univ.filter (fun m ↦ m ∈ A), w ∈ fiber Finset.univ f m} := by
    ext w
    change w ∈ L ↔ ∃ m ∈ Finset.univ.filter (fun m ↦ m ∈ A),
      w ∈ allLetters Finset.univ ∧ f (FreeMonoid.ofList w) = m
    rw [hrec (FreeMonoid.ofList w)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      exact ⟨f (FreeMonoid.ofList w), hw, (fun b _ ↦ Finset.mem_univ b), rfl⟩
    · rintro ⟨m, hm, _, hfm⟩
      exact hfm ▸ hm
  exact heq.symm ▸ hU

/-- **Schützenberger's theorem, converse direction: aperiodic syntactic monoid implies
star-free.** Source: Schützenberger, "On finite monoids having only trivial subgroups",
Information and Control 8 (1965), 190-194. -/
public theorem schutzenberger_converse {Symbol : Type} [Finite Symbol]
    {L : Language Symbol} (hL : L.IsRegular) (h : IsAperiodic (SyntacticMonoid L)) :
    IsStarFree L := by
  let _ : Finite (SyntacticMonoid L) := finite_syntacticMonoid_of_isRegular hL
  exact starFree_finite_recognizer (syntacticMorphism L) (syntacticAccept L)
    (recognizes_syntacticMorphism L) h

end Cslib.Language.SchutzenbergerConverseWanted
