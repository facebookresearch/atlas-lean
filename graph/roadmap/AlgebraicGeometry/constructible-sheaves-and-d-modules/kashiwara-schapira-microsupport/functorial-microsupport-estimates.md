# Functorial microsupport bounds under direct and inverse images

For a $C^\infty$ map $f \colon X \to Y$ between smooth manifolds, the induced cotangent correspondence controls the microsupport of the derived proper direct image $Rf_* F$ and of the non-characteristic inverse image $f^{-1} G$, providing the sheaf-theoretic counterpart to Hörmander's wavefront pushforward and pullback bounds.

Consider the canonical cotangent correspondence associated to $f \colon X \to Y$:

$$
T^*X \xleftarrow{\ f_d\ } X \times_Y T^*Y \xrightarrow{\ f_\pi\ } T^*Y,
$$

where $f_d(x, \eta) = (x, (df_x)^t \eta)$ and $f_\pi(x, \eta) = (f(x), \eta)$.

**Theorem (Kashiwara–Schapira).**

1. **Proper direct image.** If $F \in D^b(\mathbf{k}_X)$ and $f|_{\operatorname{supp}(F)} \colon \operatorname{supp}(F) \to Y$ is proper, then

$$
\operatorname{SS}(Rf_* F) \subseteq f_\pi\bigl(f_d^{-1}(\operatorname{SS}(F))\bigr).
$$

2. **Non-characteristic inverse image.** Let $G \in D^b(\mathbf{k}_Y)$ and assume $f$ is *non-characteristic* for $G$, meaning that no nonzero covector in $\operatorname{SS}(G)$ is conormal to $f$:

$$
f_d^{-1}(T^*_X X) \cap f_\pi^{-1}(\operatorname{SS}(G)) \subseteq X \times_Y T^*_Y Y.
$$

Then

$$
\operatorname{SS}(f^{-1} G) \subseteq f_d\bigl(f_\pi^{-1}(\operatorname{SS}(G))\bigr),
$$

and the canonical comparison morphism $f^{-1} G \otimes^L \omega_{X/Y} \xrightarrow{\sim} f^! G$ is an isomorphism in $D^b(\mathbf{k}_X)$ (where $\omega_{X/Y} = f^! \mathbf{k}_Y$ is the relative dualizing complex).

## Depends on

- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)
- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../../../Analysis/operator-theory/fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)

## Proof depends on

- [Microlocal Morse lemma (non-characteristic deformation)](microlocal-morse-lemma.md)
- [Conic closedness, base support, and triangle inequality for microsupport](microsupport-conic-closedness-and-triangle-inequality.md)

## Sources

- Masaki Kashiwara and Pierre Schapira, *Sheaves on Manifolds*, Grundlehren der mathematischen Wissenschaften 292, Springer, 1990, Propositions 5.4.4 and 5.4.13, [DOI: 10.1007/978-3-662-02661-8](https://doi.org/10.1007/978-3-662-02661-8).
