# A finite extension meeting a Galois extension in the base is linearly disjoint from it

Let $A$ and $B$ be intermediate fields of a field extension $E/F$, with $A/F$ Galois, not necessarily finite, and $B/F$ finite, such that $A \cap B = F$. Then $A$ and $B$ are linearly disjoint over $F$.

For finite $A$ this is Mathlib's `IntermediateField.LinearDisjoint.of_inf_eq_bot`, which follows from the degree formula of Milne's Corollary 3.20; the general case reduces to it because a Galois extension is a directed union of finite Galois extensions.

## Sources

- J. S. Milne, *Fields and Galois Theory* (v5.10), <https://www.jmilne.org/math/CourseNotes/FT.pdf>:
  Proposition 3.19 and Corollary 3.20, pp. 40–41 ($[EL : F] = [E : F][L : F]/[E \cap L : F]$ for $E/F$ Galois
  and $L/F$ finite); §7, p. 95 (a Galois extension is a directed union of finite Galois extensions).
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Lemma 1.84, p. 33 ("$K^{\mathrm{ur}}$ … and $L$ are linearly disjoint over $K$").
