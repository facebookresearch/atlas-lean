# Size Extensivity of Coupled Cluster and Failure of Truncated CI

For noninteracting fragments with a product reference, sums of fragment solutions solve every truncated coupled-cluster method and give additive energies, while truncated CI recovers a vanishing fraction of the correlation energy.

**Coupled-cluster part.** Let the spin orbitals split into disjoint sets belonging to fragments $A$ and $B$, and let $H = H_A + H_B$, where $H_A$ and $H_B$ are particle-number-conserving operators with at most two-body terms acting only on the orbitals of $A$ and of $B$, respectively. Let $\Phi_0 = \Phi_A \wedge \Phi_B$ be the product of reference determinants of the fragments. Fix a truncation level $k \ge 1$ and call an excitation admissible if its rank is at most $k$. Suppose the cluster operator $T_A$, built from admissible excitations of $A$, solves the truncated CC equations of $A$ with energy $E_A$, and similarly $T_B$ with energy $E_B$.

**Theorem.** The operator $T = T_A + T_B$ solves the truncated CC equations of the composite system at level $k$, that is $\langle \Phi_\mu | e^{-T} H e^{T} | \Phi_0 \rangle = 0$ for every admissible composite excitation $\mu$, and its energy is

$$
\langle \Phi_0 | e^{-T} H e^{T} | \Phi_0 \rangle = E_A + E_B .
$$

**Truncated CI part.** Consider $n \ge 1$ identical distinguishable fragments, each modeled by the two-dimensional space spanned by orthonormal states $\Phi$ (reference) and $D$ (doubly excited), with fragment Hamiltonian matrix

$$
h = \begin{pmatrix} e & \beta \\ \beta & e + \Delta \end{pmatrix}, \qquad e, \Delta, \beta \in \mathbb{R}, \ \beta \neq 0 .
$$

Let $H_n = \sum_{k=1}^{n} h_k$ act on the $n$-fold tensor product, $\Phi_0 = \Phi \otimes \cdots \otimes \Phi$, and $D_k$ the product state with $D$ in slot $k$ and $\Phi$ elsewhere. The exact fragment correlation energy is $\epsilon = \frac{1}{2}(\Delta - \sqrt{\Delta^2 + 4\beta^2}) < 0$, and the exact composite correlation energy is $n\epsilon$, which is also the CCD result.

**Theorem.** The lowest eigenvalue of $H_n$ compressed to the doubles-only CI space $\mathrm{span}\{\Phi_0, D_1, \dots, D_n\}$ is $ne + \epsilon_{\mathrm{CI}}(n)$ with

$$
\epsilon_{\mathrm{CI}}(n) = \frac{1}{2}\Big( \Delta - \sqrt{\Delta^2 + 4n\beta^2} \Big) .
$$

Hence $\epsilon_{\mathrm{CI}}(n) / n \to 0$ and $\epsilon_{\mathrm{CI}}(n) / (n\epsilon) \to 0$ as $n \to \infty$, so truncated CI is not size extensive.

## Context

Size extensivity, the linear scaling of correlation energy with the number of noninteracting copies, separates coupled cluster from truncated configuration interaction. The model computation, standard for $n$ separated two-electron systems such as helium atoms, shows that the CI correlation energy grows only like $\sqrt{n}$.

## Depends on

- [Exponential Parametrization Theorem of Coupled Cluster](coupled-cluster-exponential-bijection.md)

## Proof depends on

- [Exponential Parametrization Theorem of Coupled Cluster](coupled-cluster-exponential-bijection.md)

## Expansion

Even operators on disjoint orbital sets commute, so $e^{-T} H e^{T} = \bar{H}_A + \bar{H}_B$ with $\bar{H}_A = e^{-T_A} H_A e^{T_A}$, and $\bar{H}_A \Phi_0 = (\bar{H}_A \Phi_A) \wedge \Phi_B$. Projecting on an admissible composite excitation, mixed excitations have zero overlap, pure $A$ excitations reduce to the fragment equations of $A$, and the $\bar{H}_B$ term contributes zero because the $A$ part is orthogonal to $\Phi_A$; the energy splits the same way. For the CI model, $\langle D_k | H_n | D_l \rangle = (ne + \Delta)\delta_{kl}$ and $\langle D_k | H_n | \Phi_0 \rangle = \beta$, so the symmetric combination $n^{-1/2} \sum_k D_k$ couples to $\Phi_0$ with strength $\sqrt{n}\beta$ and the orthogonal combinations have eigenvalue $ne + \Delta$, which lies above $ne + \epsilon_{\mathrm{CI}}(n)$; CCD is exact on each two-level fragment since $T^2 = 0$ there. A fully rigorous proof needs graded commutation for operators on disjoint modes, wedge products of fragment determinants, and the $2 \times 2$ eigenvalue formula.

## Sources

- [R. J. Bartlett, Many-body perturbation theory and coupled cluster theory for electron correlation in molecules, Annu. Rev. Phys. Chem. 32 (1981) 359-401](https://doi.org/10.1146/annurev.pc.32.100181.002043)
- [I. Shavitt and R. J. Bartlett, Many-Body Methods in Chemistry and Physics, Cambridge Univ. Press (2009), Ch. 1](https://doi.org/10.1017/CBO9780511596834)
