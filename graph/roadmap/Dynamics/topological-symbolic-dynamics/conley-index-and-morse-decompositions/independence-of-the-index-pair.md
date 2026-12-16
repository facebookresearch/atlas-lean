# Index pairs of the same isolated invariant set have homotopy equivalent quotients

Different index pairs of one isolated invariant set can look topologically different, but collapsing their exit sets always gives pointed spaces of the same homotopy type.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow, let $S$ be an isolated invariant set of $\varphi$, and let $(N,L)$ be an index pair for $S$ ([Index pair for an isolated invariant set of a flow](index-pair.md)). The *quotient* $N/L$ is the space obtained from $N$ by collapsing $L$ to a single point $[L]$, with the quotient topology, pointed at $[L]$; when $L = \varnothing$, $N/\varnothing$ is $N$ together with a disjoint base point $[\varnothing]$. Two pointed spaces $(Y,y_0)$ and $(Z,z_0)$ are *homotopy equivalent* if there are continuous base-point-preserving maps $u : Y \to Z$ and $v : Z \to Y$ such that $v \circ u$ and $u \circ v$ are homotopic to the identities through base-point-preserving maps.

**Theorem (Conley).** If $(N,L)$ and $(N',L')$ are index pairs for the same isolated invariant set $S$, then the pointed spaces $(N/L,[L])$ and $(N'/L',[L'])$ are homotopy equivalent.

## Remarks

The source's claims beyond the statement above. Moeckel (§2, p. 237) notes that the homotopy equivalences can be built from the flow itself, and that keeping a flow-induced homotopy class of equivalences between every two quotients gives a finer invariant, the Conley index as a connected simple system (credited to D. Salamon). Mischaikow (§5, p. 14) lists as the first basic property of the Conley index that it depends only on the isolated invariant set, so that two isolating neighborhoods with the same invariant part have the same index.

## Depends on

- [Index pair for an isolated invariant set of a flow](index-pair.md)

## Proof depends on

None.

## Sources

- D. Salamon, "Connected simple systems and the Conley index of isolated invariant sets", Transactions of the American Mathematical Society 291 (1985), no. 1, 1–41, §4.2, Lemma 4.7, p. 17 (a flow-induced map between the quotients of two index pairs), Definition 4.9, p. 18, and Theorem 4.10, p. 19 (the homotopy index $h(S)$ does not depend on the index pair), <https://people.math.ethz.ch/~salamon/PREPRINTS/conleyindex85.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §2, p. 237 (the quotient $N_1/N_0$ with its distinguished point; the quotients of two index pairs of one isolated invariant set are homotopy equivalent, credited to Conley and to Salamon), <https://doi.org/10.1017/S0143385700009445>.
- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §5, pp. 14–15 (the index is an index of isolated invariant sets; the pointed quotient $(N/L,[L])$), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
