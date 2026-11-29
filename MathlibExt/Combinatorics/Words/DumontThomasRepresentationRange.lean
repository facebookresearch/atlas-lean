/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasAcceptedWords

/-!
# The image of Dumont–Thomas complement numeration

For a substitution and a two-sided periodic point of least period $p$ with both seed letters
growing, the representation words are exactly the words accepted by the seed automaton whose
length is $1$ modulo $p$ and whose prefix is neither a sign $0$ followed by $p$ zeros nor a
sign $1$ followed by $p$ last-letter digits from the left seed. The alphabet can be arbitrary,
rather than finite as in the paper: each digit is checked against the finite image of the
current letter.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*,
  INTEGERS 24 (2024), Article A112, pp. 1–27, Lemma 8.3 (p. 23), using admissible paths
  (Lemmas 3.6 and 3.8), the representation conditions in Definition 4.3 and Theorems 4.1 and
  4.2, and the neutral words from Section 7.
  <https://math.colgate.edu/~integers/y112/y112.pdf>
* Jean-Marie Dumont and Alain Thomas, *Systèmes de numération et fonctions fractales relatifs
  aux substitutions*, Theoretical Computer Science 65 (2) (1989), pp. 153–169, original
  admissible sequences and right-infinite numeration (Theorem 1.5).
* The left seed identity mirrors `MetaMathlibExt.IsTwoSidedPeriodicPoint.iterate_right_seed`.
  The nonemptiness argument for positive positions follows
  `MetaMathlibExt.dumontThomasRep_quotient_remainder_pos`. Both are in
  `MathlibExt/Combinatorics/Words/DumontThomasNumeration.lean`.
-/

namespace MetaMathlibExt

private def digits {A : Type*} (k : ℕ) (s : ℕ → List A × A) : List ℕ :=
  (List.range k).reverse.map fun j => (s j).1.length

private def expansion {A : Type*} (η : A → List A) (k : ℕ) (s : ℕ → List A × A) : List A :=
  ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten

private theorem map_reverse_range {B : Type*} (k : ℕ) (f : ℕ → B) :
    (List.range k).reverse.map f = (List.range k).map (fun i => f (k - 1 - i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]

private theorem take_digits {A : Type*} {k p : ℕ} (hpk : p ≤ k) (s : ℕ → List A × A) :
    (digits k s).take p = digits p (fun j => s (j + (k - p))) := by
  simp only [digits, map_reverse_range]
  apply List.ext_getElem
  · simp [Nat.min_eq_left hpk]
  · intro i hi hj
    have hip : i < p := by simpa using hj
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    rw [show p - 1 - i + (k - p) = k - 1 - i by omega]

private theorem digits_prefix_iff {A : Type*} {k p : ℕ} (hpk : p ≤ k)
    (s : ℕ → List A × A) {v : List ℕ} (hv : v.length = p) :
    v <+: digits k s ↔ digits p (fun j => s (j + (k - p))) = v := by
  rw [List.prefix_iff_eq_take, hv, take_digits hpk, eq_comm]

private theorem expansion_prefix_at {A : Type*} (η : A → List A) {k : ℕ} (hk : 0 < k)
    {a : A} {s : ℕ → List A × A} (hs : IsLetterAdmissibleSequence η a s (k - 1)) :
    expansion η k s ++ [(s 0).2] <+: morphIterate η k [a] := by
  simpa only [expansion, Nat.sub_add_cancel hk] using hs.expansion_prefix η s (k - 1) a

private theorem exists_path {A : Type*} (η : A → List A) (hη : IsSubstitution η) (a : A)
    (v : List ℕ) (hv : 0 < v.length) (h : (substitutionAutomaton η a v).isSome) :
    ∃ s, IsLetterAdmissibleSequence η a s (v.length - 1) ∧ digits v.length s = v := by
  let d : ℕ → ℕ := fun j => v.reverse[j]?.getD 0
  have hlist : (List.range v.length).reverse.map d = v := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hrev : v.length - 1 - i < v.reverse.length := by simp; omega
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range,
        d, List.getElem?_eq_getElem hrev, Option.getD_some]
      simp only [show v.length - 1 - (v.length - 1 - i) = i by omega]
  have hr := (map_reverse_range _ d).symm.trans hlist
  obtain ⟨s, hs, hd⟩ := exists_letterAdmissibleSequence_of_accepted η hη v.length hv a d
    (by rwa [hr])
  refine ⟨s, hs, ?_⟩
  calc
    digits v.length s = (List.range v.length).reverse.map d :=
      List.map_congr_left fun j hj => hd j (List.mem_range.mp (List.mem_reverse.mp hj))
    _ = v := hlist

private theorem run_digits {A : Type*} (η : A → List A) (hη : IsSubstitution η) {k : ℕ}
    (hk : 0 < k) (a : A) {s : ℕ → List A × A}
    (hs : IsLetterAdmissibleSequence η a s (k - 1)) :
    (substitutionAutomaton η a (digits k s)).isSome := by
  rw [digits, map_reverse_range]
  have hr := substitutionAutomaton_admissibleSequence η hη k hk a s hs 0 hk
  rw [Nat.sub_zero] at hr
  rw [hr]
  rfl

private theorem zero_prefix_iff {A : Type*} {k p : ℕ} (hpk : p ≤ k) (s : ℕ → List A × A) :
    List.replicate p 0 <+: digits k s ↔
      ((List.range p).map fun i => (s (k - 1 - i)).1).flatten = [] := by
  rw [List.prefix_iff_eq_take, List.length_replicate, take_digits hpk, eq_comm]
  have htop : ((List.range p).reverse.map fun j => (s (j + (k - p))).1) =
      (List.range p).map (fun i => (s (k - 1 - i)).1) := by
    rw [map_reverse_range]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [show p - 1 - i + (k - p) = k - 1 - i by omega]
  have hd : digits p (fun j => s (j + (k - p))) =
      ((List.range p).map fun i => (s (k - 1 - i)).1).map List.length := by
    rw [← htop, List.map_map]
    rfl
  simp only [hd, List.eq_replicate_iff, List.length_map, List.length_range,
    true_and, List.flatten_eq_nil_iff, List.forall_mem_map, List.length_eq_zero_iff]

private theorem morphIterate_nonempty {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    (n : ℕ) {w : List A} (hw : w ≠ []) : morphIterate η n w ≠ [] := by
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hw
  change morphIterate η n ([c] ++ rest) ≠ []
  rw [morphIterate_append]
  simp [morphIterate_singleton_ne_nil hη]

private theorem expansion_nonempty {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    {p k : ℕ} (hpk : p ≤ k) (s : ℕ → List A × A)
    (htop : ((List.range p).map fun i => (s (k - 1 - i)).1).flatten ≠ []) :
    0 < (expansion η k s).length := by
  obtain ⟨_, hmem, hne⟩ := List.flatten_ne_nil_iff.mp htop
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
  let j := k - 1 - i
  have hj : j < k := by
    have := List.mem_range.mp hi
    dsimp only [j]
    omega
  exact List.length_pos_iff.mpr (List.flatten_ne_nil_iff.mpr
    ⟨_, List.mem_map.mpr ⟨j, List.mem_reverse.mpr (List.mem_range.mpr hj), rfl⟩,
      morphIterate_nonempty η hη j hne⟩)

private theorem last_digits_take {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    (a : A) {p k : ℕ} (hpk : p ≤ k) :
    (lastLetterDigits η k a).take p = lastLetterDigits η p a := by
  induction p generalizing k a with
  | zero => rfl
  | succ p ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hb := List.getLast?_eq_some_getLast (isNonErasing_iff.mp hη a)
      rw [lastLetterDigits_succ_of_getLast? η k a _ hb,
        lastLetterDigits_succ_of_getLast? η p a _ hb, List.take_succ_cons, ih _ (by omega)]

private theorem last_digits_length {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    (a : A) (k : ℕ) : (lastLetterDigits η k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [lastLetterDigits_succ_of_getLast? η k a _
      (List.getLast?_eq_some_getLast (isNonErasing_iff.mp hη a)), List.length_cons, ih]

-- A path consumes the entire image precisely when it chooses the last child at each step.
private theorem expansion_eq_iff_last {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    (s : ℕ → List A × A) (k : ℕ) (a : A) (hs : IsLetterAdmissibleSequence η a s k) :
    expansion η (k + 1) s ++ [(s 0).2] = morphIterate η (k + 1) [a] ↔
      digits (k + 1) s = lastLetterDigits η (k + 1) a := by
  induction k generalizing a with
  | zero =>
    obtain ⟨rest, hrest⟩ := hs.2
    let b := (η a).getLast (isNonErasing_iff.mp hη a)
    have hb : (η a).getLast? = some b := List.getLast?_eq_some_getLast _
    have hlen : (η a).length - 1 = (s 0).1.length + rest.length := by
      rw [← hrest]
      simp
    simp only [Nat.zero_add, expansion, digits, List.range_one, List.reverse_singleton,
      List.map_singleton, List.flatten_singleton]
    rw [morphIterate_succ_right, morphExtend_singleton, morphIterate_zero, morphIterate_zero,
      lastLetterDigits_succ_of_getLast? η 0 a b hb, hlen, ← hrest]
    change (s 0).1 ++ [(s 0).2] = ((s 0).1 ++ [(s 0).2]) ++ rest ↔
      [(s 0).1.length] = [(s 0).1.length + rest.length]
    rw [List.singleton_inj, eq_comm (a := ((s 0).1 ++ [(s 0).2])),
      List.append_right_eq_self, ← List.length_eq_zero_iff]
    omega
  | succ k ih =>
    obtain ⟨rest, hrest⟩ := hs.2
    have hshort : IsLetterAdmissibleSequence η (s (k + 1)).2 s k :=
      ⟨fun i hi => hs.1 i (by omega), hs.1 k (by omega)⟩
    have hpre := expansion_prefix_at η (Nat.succ_pos k) hshort
    let b := (η a).getLast (isNonErasing_iff.mp hη a)
    have hb : (η a).getLast? = some b := List.getLast?_eq_some_getLast _
    have hlen : (η a).length - 1 = (s (k + 1)).1.length + rest.length := by
      rw [← hrest]
      simp
    simp only [expansion, digits, List.range_succ (n := k + 1), List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, List.flatten_cons,
      List.append_assoc, morphIterate_succ_right η (k + 1), morphExtend_singleton,
      lastLetterDigits_succ_of_getLast? η (k + 1) a b hb, List.cons.injEq, hlen]
    change morphIterate η (k + 1) (s (k + 1)).1 ++
        (expansion η (k + 1) s ++ [(s 0).2]) = morphIterate η (k + 1) (η a) ↔
      (s (k + 1)).1.length = (s (k + 1)).1.length + rest.length ∧
        digits (k + 1) s = lastLetterDigits η (k + 1) b
    by_cases hr : rest = []
    · subst rest
      simp only [List.append_nil] at hrest
      have ha : (s (k + 1)).2 = b := by
        rw [← hrest, List.getLast?_concat] at hb
        exact Option.some.inj hb
      rw [← hrest, morphIterate_append, List.append_cancel_left_eq]
      simpa only [ha, List.length_nil, Nat.add_zero, true_and] using ih (s (k + 1)).2 hshort
    · have hpos := List.length_pos_iff.mpr hr
      have hafter : 0 < (morphIterate η (k + 1) rest).length :=
        List.length_pos_iff.mpr (morphIterate_nonempty η hη (k + 1) hr)
      have hbefore : (expansion η (k + 1) s ++ [(s 0).2]).length ≤
          (morphIterate η (k + 1) [(s (k + 1)).2]).length := hpre.length_le
      have hsplit : morphIterate η (k + 1) (η a) = morphIterate η (k + 1) (s (k + 1)).1 ++
          (morphIterate η (k + 1) [(s (k + 1)).2] ++ morphIterate η (k + 1) rest) := by
        rw [← hrest, List.append_assoc, morphIterate_append, morphIterate_append]
      rw [hsplit, List.append_cancel_left_eq]
      constructor
      · intro he
        have hl := congrArg List.length he
        simp only [List.length_append] at hl hbefore
        omega
      · intro h
        have := h.1
        omega

private theorem last_prefix_iff {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    {p k : ℕ} (hp : 0 < p) (hpk : p ≤ k) (a : A) (s : ℕ → List A × A)
    (hs : IsLetterAdmissibleSequence η a s (k - 1)) :
    lastLetterDigits η p a <+: digits k s ↔
      ((List.range p).map fun i => morphIterate η (p - 1 - i) (s (k - 1 - i)).1).flatten ++
        [(s (k - p)).2] = morphIterate η p [a] := by
  let t : ℕ → List A × A := fun j => s (j + (k - p))
  have ht : IsLetterAdmissibleSequence η a t (p - 1) := by
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa only [t, Nat.add_right_comm i 1 (k - p)] using hs.1 (i + (k - p)) (by omega)
    · simpa only [t, show p - 1 + (k - p) = k - 1 by omega] using hs.2
  have he : expansion η p t =
      ((List.range p).map fun i => morphIterate η (p - 1 - i) (s (k - 1 - i)).1).flatten := by
    rw [expansion, map_reverse_range]
    congr 1
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp only [t, show p - 1 - i + (k - p) = k - 1 - i by omega]
  rw [digits_prefix_iff hpk s (last_digits_length η hη a p), ← he]
  simpa only [t, Nat.zero_add, Nat.sub_add_cancel hp] using
    (expansion_eq_iff_last η hη t (p - 1) a ht).symm

private theorem expansion_before_last {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    {p k : ℕ} (hpk : p ≤ k) (hk : 0 < k) (a : A) (s : ℕ → List A × A)
    (hs : IsLetterAdmissibleSequence η a s (k - 1))
    (htop : ¬ lastLetterDigits η p a <+: digits k s) :
    (expansion η k s).length + 2 ≤ (morphIterate η k [a]).length := by
  have hpre := expansion_prefix_at η hk hs
  have hlen := hpre.length_le
  have hne : expansion η k s ++ [(s 0).2] ≠ morphIterate η k [a] := by
    intro he
    have hd : digits k s = lastLetterDigits η k a := by
      have h := (expansion_eq_iff_last η hη s (k - 1) a hs)
      rw [Nat.sub_add_cancel hk] at h
      exact h.mp he
    apply htop
    rw [hd, ← last_digits_take η hη a hpk]
    exact List.take_prefix _ _
  have hlt := lt_of_le_of_ne hlen (fun hl => hne (hpre.eq_of_length hl))
  simpa only [List.length_append, List.length_singleton, Nat.succ_le_iff] using hlt

private theorem iterate_left_seed {A : Type*} {η : A → List A} {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriodicPoint η u p) (k : ℕ) (hk : p ∣ k) :
    morphIterate η k [u (-1)] =
      (List.range (morphIterate η k [u (-1)]).length).reverse.map
        (fun j : ℕ => u (-1 - (j : ℤ))) := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simp [morphIterate_zero, List.range_one]
  | succ m ih =>
    rw [Nat.mul_succ, morphIterate_add, ih]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      let l := morphIterate η p
        ((List.range (morphIterate η (p * m) [u (-1)]).length).reverse.map
          (fun j : ℕ => u (-1 - (j : ℤ))))
      have hidx : l.length - 1 - i < l.length := by dsimp only [l]; omega
      have hback : l.length - 1 - (l.length - 1 - i) = i := by dsimp only [l]; omega
      simpa only [l, hback, List.getElem_map, List.getElem_reverse, List.length_range,
        List.getElem_range] using hu.2.2 _ (l.length - 1 - i) hidx

private theorem prefix_eq_map_range {A : Type*} {m : List A} {n : ℕ} (f : ℕ → A)
    (h : m <+: (List.range n).map f) : (List.range m.length).map f = m := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simpa only [List.getElem_map, List.getElem_range] using (h.getElem hi).symm

private theorem left_prefix {A : Type*} {η : A → List A} {u : ℤ → A} {p k : ℕ} {m : List A}
    (hu : IsTwoSidedPeriodicPoint η u p) (hk : p ∣ k) (hm : m <+: morphIterate η k [u (-1)]) :
    (List.range m.length).map (fun i : ℕ => u ((i : ℤ) - (morphIterate η k [u (-1)]).length)) =
      m := by
  have himage := iterate_left_seed hu k hk
  have hlen := hm.length_le
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have he := hm.getElem hi
    rw [List.getElem_of_eq himage] at he
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range] at he
    simp only [List.getElem_map, List.getElem_range]
    rw [he]
    congr 1
    omega

private theorem singleton_mem_language {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    (u : ℤ → A) {p : ℕ} (hp : 0 < p) :
    [0] ∈ dumontThomasLanguage η u p ∧ [1] ∈ dumontThomasLanguage η u p := by
  have hz (d : ℕ) : ¬ (0 :: List.replicate p 0) <+: [d] := by
    intro h
    have := h.length_le
    simp at this
    omega
  have hn (d : ℕ) : ¬ (1 :: lastLetterDigits η p (u (-1))) <+: [d] := by
    intro h
    have := h.length_le
    simp [last_digits_length η hη] at this
    omega
  simp only [mem_dumontThomasLanguage]
  exact ⟨⟨⟨0, by simp⟩, by simp [seedAutomaton_zero_cons, substitutionAutomaton_nil], hz 0, hn 0⟩,
    ⟨⟨0, by simp⟩, by simp [seedAutomaton_one_cons, substitutionAutomaton_nil], hz 1, hn 1⟩⟩

/-- **The image of the Dumont–Thomas complement representation.** Let $\eta$ be a substitution
on an alphabet $A$, and let $u : \mathbb{Z} \to A$ be a two-sided periodic point of $\eta$
whose least period is $p$ and whose seed letters $u_{-1}$ and $u_0$ are growing
($|\eta^k(u_{-1})| \to \infty$ and $|\eta^k(u_0)| \to \infty$ as $k \to \infty$). Let
$\mathcal{A}_{\eta,s}$ be the automaton of the seed $s = u_{-1}|u_0$. A word $w$ of natural
numbers is the Dumont–Thomas complement representation $\mathrm{rep}_u(n)$ (with respect to
$\eta$, $u$ and $p$) of some $n \in \mathbb{Z}$ if and only if $w$ lies in the image language
of $\eta$, $u$ and $p$: the length of $w$ is $\ell p + 1$ for some $\ell \in \mathbb{N}$,
$\mathcal{A}_{\eta,s}$ accepts $w$, and $w$ starts neither with $0\,0^p$ nor with
$1\,\mathrm{last}_{\eta,p}(u_{-1})$, where $\mathrm{last}_{\eta,p}(u_{-1})$ is the digit word
along last letters with $p$ steps starting from $u_{-1}$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 8.3. -/
public theorem range_dumontThomasRep {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (hu : IsPeriodicPointWithGrowingSeed η u p) (w : List ℕ) :
    (∃ n, IsDumontThomasRep η u p n w) ↔ w ∈ dumontThomasLanguage η u p := by
  have hη : IsSubstitution η := hu.1
  have hne := hη.isNonErasing
  have hper := hu.isTwoSidedPeriodicPoint
  have hp : 0 < p := hper.one_le
  have hsingle := singleton_mem_language η hne u hp
  constructor
  · rintro ⟨n, (⟨_, rfl⟩ | ⟨_, rfl⟩ | hpos | hneg)⟩
    · exact hsingle.1
    · exact hsingle.2
    · obtain ⟨N, k, s, hN, _, hk, hs, htop, hpre, rfl⟩ := hpos
      have hkpos : 0 < k := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hpre
        omega
      have hpk := Nat.le_of_dvd hkpos hk
      apply (mem_dumontThomasLanguage η u p _).mpr
      refine ⟨?_, ?_, ?_, by simp⟩
      · obtain ⟨q, hq⟩ := hk
        exact ⟨q, by simp [Nat.mul_comm q p, ← hq]⟩
      · rw [seedAutomaton_zero_cons]
        exact run_digits η hη hkpos (u 0) hs
      · simpa only [digits, List.cons_prefix_cons, true_and] using
          (mt (zero_prefix_iff hpk s).mp htop)
    · obtain ⟨N, k, s, hN, _, hk, hNk, hs, htop, _, rfl⟩ := hneg
      have hkpos : 0 < k := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h, morphIterate_zero] at hNk
        omega
      have hpk := Nat.le_of_dvd hkpos hk
      apply (mem_dumontThomasLanguage η u p _).mpr
      refine ⟨?_, ?_, by simp, ?_⟩
      · obtain ⟨q, hq⟩ := hk
        exact ⟨q, by simp [Nat.mul_comm q p, ← hq]⟩
      · rw [seedAutomaton_one_cons]
        exact run_digits η hη hkpos (u (-1)) hs
      · simpa only [digits, List.cons_prefix_cons, true_and] using
          (mt (last_prefix_iff η hne hp hpk (u (-1)) s hs).mp htop)
  · intro h
    obtain ⟨hlen, haccept, hzero, hlast⟩ := (mem_dumontThomasLanguage η u p w).mp h
    cases w with
    | nil => simp [seedAutomaton_nil] at haccept
    | cons d v =>
      have hk : p ∣ v.length := by
        obtain ⟨q, hq⟩ := hlen
        exact ⟨q, by simpa only [Nat.mul_comm p q, List.length_cons, Nat.add_right_cancel_iff]
          using hq⟩
      cases d with
      | zero =>
        by_cases hv : v.length = 0
        · rw [List.length_eq_zero_iff.mp hv]
          exact ⟨0, isDumontThomasRep_zero η u p⟩
        have hvpos := Nat.pos_of_ne_zero hv
        have hpk := Nat.le_of_dvd hvpos hk
        rw [seedAutomaton_zero_cons] at haccept
        obtain ⟨s, hs, hd⟩ := exists_path η hη (u 0) v hvpos haccept
        have htop : ¬ List.replicate p 0 <+: digits v.length s := by
          simpa only [hd, List.cons_prefix_cons, true_and] using hzero
        have hn := (zero_prefix_iff hpk s).not.mp htop
        let m := expansion η v.length s
        have hN := expansion_nonempty η hne hpk s hn
        have hpre : m <+: (List.range (morphIterate η v.length [u 0]).length).map
            (fun j : ℕ => u j) := by
          rw [← hper.iterate_right_seed v.length hk]
          exact (List.prefix_append m [(s 0).2]).trans (expansion_prefix_at η hvpos hs)
        refine ⟨(m.length : ℤ), ?_⟩
        rw [← hd]
        exact IsDumontThomasRep.of_pos hN hk hs hn (prefix_eq_map_range _ hpre)
      | succ d =>
        cases d with
        | zero =>
          by_cases hv : v.length = 0
          · rw [List.length_eq_zero_iff.mp hv]
            exact ⟨-1, isDumontThomasRep_neg_one η u p⟩
          have hvpos := Nat.pos_of_ne_zero hv
          have hpk := Nat.le_of_dvd hvpos hk
          rw [seedAutomaton_one_cons] at haccept
          obtain ⟨s, hs, hd⟩ := exists_path η hη (u (-1)) v hvpos haccept
          have htop : ¬ lastLetterDigits η p (u (-1)) <+: digits v.length s := by
            simpa only [hd, List.cons_prefix_cons, true_and] using hlast
          have hn := (last_prefix_iff η hne hp hpk (u (-1)) s hs).not.mp htop
          let m := expansion η v.length s
          let L := (morphIterate η v.length [u (-1)]).length
          let N := L - m.length
          have hbound : m.length + 2 ≤ L := expansion_before_last η hne hpk hvpos (u (-1)) s hs htop
          have hpre : m <+: morphIterate η v.length [u (-1)] :=
            (List.prefix_append m [(s 0).2]).trans (expansion_prefix_at η hvpos hs)
          have heq : L - N = m.length := by dsimp only [N]; omega
          have hprefix := left_prefix hper hk hpre
          rw [← heq] at hprefix
          exact ⟨-(N : ℤ), Or.inr (Or.inr (Or.inr
            ⟨N, v.length, s, by dsimp only [N]; omega, rfl, hk, Nat.sub_le .., hs,
              hn, hprefix, congrArg (List.cons 1) hd.symm⟩))⟩
        | succ d => simp [seedAutomaton] at haccept

end MetaMathlibExt
