# Galois group of a compositum with a finite Galois extension

Let $K$ and $L$ be intermediate fields of a field extension $E/F$ with $K/F$ finite Galois, $K \sqcup L = E$ and $K \sqcap L = F$. Then restriction to $K$,

$$\operatorname{Gal}(E/L) \to \operatorname{Gal}(K/F), \qquad \sigma \mapsto \sigma|_K,$$

is bijective: this is the case of Milne's Proposition 3.19 where the two factors meet in the base field. As a group isomorphism $\operatorname{Gal}(E/L) \cong \operatorname{Gal}(K/F)$ it is `IntermediateField.restrictRestrictAlgEquivMapMulEquiv`.

## Sources

- J. S. Milne, *Fields and Galois Theory* (v5.10), <https://www.jmilne.org/math/CourseNotes/FT.pdf>:
  Proposition 3.19 and its proof, pp. 40–41 ($\operatorname{Gal}(EL/L) \cong \operatorname{Gal}(E/E \cap L)$ for
  $E/F$ Galois, of which this is the case $E \cap L = K$), and Corollary 3.20, p. 41.
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Lemma 1.84, p. 33 ("then $\operatorname{Gal}(L'/K') = \operatorname{Gal}(L/K)$").
