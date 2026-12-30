# Zero-resonant twisted de Rham complex

Let $M$ be a closed oriented smooth manifold of dimension $n=2m+1\ge 3$, let $X$ be the Reeb field of a smooth contact Anosov flow on $M$, and let $(E,\nabla)$ be a finite-rank complex vector bundle with a flat connection. Write $E_u$ for the unstable tangent bundle and $E_u^*$ for the annihilator of $\mathbb R X\oplus E_u$ in $T^*M$. Let $d_\nabla$ be the exterior covariant derivative and $\iota_X$ contraction by $X$, taken to be zero in degree zero. Set $\mathcal L_X^\nabla=d_\nabla\iota_X+\iota_Xd_\nabla$.

Write $\Omega^k(M;E)$ for the space of smooth $E$-valued $k$-forms and $\mathcal D'^k_{E_u^*}(M;E)$ for the space of distributional $E$-valued $k$-forms whose Hörmander wavefront sets are contained in $E_u^*$. The wavefront set records the nonzero covector directions in which localized components fail to have rapid Fourier decay. Use the spectral projector $\Pi_0$ with values in these distributional forms, given by the coefficient of $s^{-1}$ in the Laurent expansion at zero of the meromorphic resolvent $(\mathcal L_X^\nabla+s)^{-1}$ acting on smooth forms. If the resolvent is holomorphic at zero, take $\Pi_0=0$. Define

$$
C^k_0(X,\nabla)=\operatorname{ran}\bigl(\Pi_0|_{\Omega^k(M;E)}\bigr)\subset\mathcal D'^k_{E_u^*}(M;E),\qquad 0\le k\le n.
$$

The complex is zero in all other degrees and has differential $d_\nabla$ restricted to these ranges. Indeed, $d_\nabla$ commutes with $\mathcal L_X^\nabla$ and hence with the resolvent and its residue, and flatness gives $d_\nabla^2=0$.

## Depends on

- [Contact Anosov flow](../anosov-and-contact-flows/contact-anosov-flow.md)
- [Wavefront set of the meromorphic Anosov resolvent kernel](../pollicott-ruelle-resonances-and-mixing/wavefront-set-of-meromorphic-resolvent.md)

## Proof depends on

None.

## Sources

- Y. Chaubet and N. V. Dang, Dynamical torsion for contact Anosov flows, Anal. PDE 17 (2024), no. 8, 2619–2681, doi:10.2140/apde.2024.17.2619, Section 5.1, equation (5-1), p. 2635, and Section 5.3, equations (5-3)–(5-5), p. 2636.
