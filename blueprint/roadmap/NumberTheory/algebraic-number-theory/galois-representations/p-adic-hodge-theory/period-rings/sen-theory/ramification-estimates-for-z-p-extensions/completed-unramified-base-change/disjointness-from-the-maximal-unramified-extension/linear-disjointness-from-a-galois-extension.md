# A finite extension meeting a Galois extension in the base is linearly disjoint from it

Let $\Omega/K$ be a field extension, $F \subseteq \Omega$ an intermediate field that is Galois over $K$, not necessarily finite, and $L \subseteq \Omega$ a finite extension of $K$ with $F \cap L = K$. Then $F$ and $L$ are linearly disjoint over $K$.

## Depends on

- linear disjointness of intermediate fields, Mathlib's `IntermediateField.LinearDisjoint`

## Proof depends on

For $F$ finite over $K$ this is Mathlib's `IntermediateField.LinearDisjoint.of_inf_eq_bot`. In general, a linear relation over $F$ among finitely many elements of $L$ has its coefficients in a finite Galois subextension $F'$ of $F/K$, the Galois closure in $F$ of the extension they generate (Mathlib's `IsGalois.normalClosure` and `IntermediateField.finiteDimensional_adjoin`); as $F' \cap L \subseteq F \cap L = K$, the finite case for $F'$ shows that the relation is trivial when the elements are linearly independent over $K$, which is linear disjointness (Mathlib's `IntermediateField.LinearDisjoint.linearIndependent_left` states the converse direction used for $F'$).

## Sources

- J. S. Milne, *Fields and Galois Theory* (v5.10), <https://www.jmilne.org/math/CourseNotes/FT.pdf>:
  Proposition 3.19 and Corollary 3.20, pp. 40–41 ($[EL : F] = [E : F][L : F]/[E \cap L : F]$ for $E/F$ Galois
  and $L/F$ finite).
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Lemma 1.84, p. 33 ("$K^{\mathrm{ur}}$ … and $L$ are linearly disjoint over $K$").
