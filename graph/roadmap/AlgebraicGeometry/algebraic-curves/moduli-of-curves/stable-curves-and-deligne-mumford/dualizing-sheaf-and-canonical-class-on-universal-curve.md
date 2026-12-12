# Relative dualizing sheaf on the universal stable curve

For any family of stable $n$-marked curves $\pi \colon \mathcal{C} \to S$ with sections $\sigma_1, \dots, \sigma_n$, the relative dualizing sheaf $\omega_\pi := \omega_{\mathcal{C}/S}$ is the unique invertible sheaf realizing Grothendieck duality for the relative Gorenstein morphism $\pi$, and $\omega_{\pi,\log} := \omega_\pi(\sum_{i=1}^n \sigma_i)$ is the logarithmic relative dualizing sheaf.

On every geometric fibre $C$ with normalization $\nu \colon \widetilde{C} \to C$ and pairs of node preimages $\{q_e', q_e''\}_{e \in E}$, the restriction $\omega_\pi|_C = \omega_C$ is defined concretely as the **Rosenlicht sheaf** of regular $1$-forms: sections over an open $U \subseteq C$ are meromorphic $1$-forms $\eta$ on $\nu^{-1}(U)$ that are regular away from the node preimages, have at worst simple poles at $q_e', q_e''$, and satisfy the opposite-residue condition

$$\operatorname{Res}_{q_e'}(\eta) + \operatorname{Res}_{q_e''}(\eta) = 0$$

at every node $e$ in $U$. Taking the Poincaré residue along each smooth section $\sigma_i$ identifies $\sigma_i^* \omega_{\pi,\log} \cong \mathcal{O}_S$, and formation of both $\omega_\pi$ and $\omega_{\pi,\log}$ commutes with arbitrary base change $S' \to S$.

## Depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Is Nodal](../../../not-yet-classified/marked-curve-stabilization/is-nodal.md)

## Proof depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Is Nodal](../../../not-yet-classified/marked-curve-stabilization/is-nodal.md)

## Sources

- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969), §1, pp. 76–77, [https://doi.org/10.1007/BF02684599](https://doi.org/10.1007/BF02684599).
- F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks $M_{g,n}$*, Math. Scand. 52 (1983), §1, pp. 163–166, [https://doi.org/10.7146/math.scand.a-12001](https://doi.org/10.7146/math.scand.a-12001).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter X, §2, pp. 86–95, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
