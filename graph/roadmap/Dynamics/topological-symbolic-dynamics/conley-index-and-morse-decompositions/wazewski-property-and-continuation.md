# Ważewski property and continuation of the Conley index

A nontrivial Conley index of an isolating neighborhood forces a nonempty invariant set inside it, and the index of an isolating neighborhood does not change along a continuous family of flows for which it stays isolating.

Let $\varphi_\lambda : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$, $\lambda \in [0,1]$, be flows forming a continuous family, meaning that $(\lambda,t,x) \mapsto \varphi_\lambda(t,x)$ is continuous on $[0,1] \times \mathbb{R} \times \mathbb{R}^n$. For an isolating neighborhood $N$ of a flow $\varphi$ ([Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)) write $h(N,\varphi)$ for the homotopy Conley index $h(\mathrm{Inv}(N,\varphi))$ of [Homotopy and homology Conley index](conley-index.md).

**Theorem.**

1. *(Ważewski property.)* Let $N$ be an isolating neighborhood of a flow $\varphi$ on $\mathbb{R}^n$. If $h(N,\varphi)$ is not the homotopy type of a one-point space, then $\mathrm{Inv}(N,\varphi) \neq \varnothing$.
2. *(Continuation.)* If a compact set $N \subseteq \mathbb{R}^n$ is an isolating neighborhood for $\varphi_\lambda$ for every $\lambda \in [0,1]$, then $h(N,\varphi_0) = h(N,\varphi_1)$; in particular the homology Conley indices of $\mathrm{Inv}(N,\varphi_0)$ and $\mathrm{Inv}(N,\varphi_1)$ are isomorphic.

Part 1 is the contrapositive of the fact that the empty set has trivial index. Part 2 is the property that lets one compute an index by deforming the flow to a simpler one, or to a numerical model whose isolating neighborhoods are certified by [Robustness of isolating neighborhoods under perturbation](robustness-of-isolating-neighborhoods.md).

## Remarks

The source's claims beyond the statement above. Mischaikow (§6, pp. 16–17) describes two uses of continuation: homotoping the system to one whose index can be computed explicitly, as in degree theory, and replacing the system by a numerically generated multivalued enclosure. Moeckel (§2, p. 244) states that when an ordered Morse decomposition is continued, the homology indices of corresponding Morse sets are naturally isomorphic, and that connection matrices are stable under continuation; compare [Continuation of attractor–repeller pairs and Morse decompositions](continuation-of-morse-decompositions.md).

## Depends on

- [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)
- [Homotopy and homology Conley index](conley-index.md)

## Proof depends on

- [Index pairs of the same isolated invariant set have homotopy equivalent quotients](independence-of-the-index-pair.md)
- [Robustness of isolating neighborhoods under perturbation](robustness-of-isolating-neighborhoods.md)

## Sources

- D. Salamon, "Connected simple systems and the Conley index of isolated invariant sets", Transactions of the American Mathematical Society 291 (1985), no. 1, 1–41, §4.2, Corollary 4.11, p. 19 (an isolated invariant set whose homotopy index is not that of a one-point space is nonempty), <https://people.math.ethz.ch/~salamon/PREPRINTS/conleyindex85.pdf>.
- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §5, pp. 14–15 (the three basic properties of the Conley index: dependence only on the isolated invariant set, the Ważewski property, and continuation along a continuous family of flows) and §6, pp. 16–17 (uses of continuation), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §0, pp. 227–228 (stability of the Conley index under perturbation) and §2, p. 244 (isomorphism of the indices of continued Morse sets), <https://doi.org/10.1017/S0143385700009445>.
