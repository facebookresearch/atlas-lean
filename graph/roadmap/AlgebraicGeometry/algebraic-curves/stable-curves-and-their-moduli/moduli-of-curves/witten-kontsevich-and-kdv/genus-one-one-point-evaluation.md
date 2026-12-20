# Genus-$1$ evaluation $\langle \tau_1 \rangle_1 = 1/24$ and the generic $\mathbb{Z}/2$ stabilizer

The fundamental genus-$1$ one-point intersection number on $\overline{\mathcal{M}}_{1,1}$ evaluates to $\langle \tau_1 \rangle_1 = \int_{\overline{\mathcal{M}}_{1,1}} \psi_1 = \frac{1}{24}$, where the factor of $\frac{1}{2}$ in the denominator $24 = 12 \cdot 2$ directly reflects the generic $\mathbb{Z}/2$ automorphism group of a pointed elliptic curve $(E, p)$.

**Theorem.** On the $1$-dimensional smooth proper Deligne–Mumford stack $\overline{\mathcal{M}}_{1,1}$,

$$\langle \tau_1 \rangle_1 = \int_{\overline{\mathcal{M}}_{1,1}} \psi_1 = \int_{\overline{\mathcal{M}}_{1,1}} \lambda_1 = \frac{1}{24}.$$

**Derivation.** Over $\overline{\mathcal{M}}_{1,1}$, every fibre of the universal curve $\pi \colon \overline{\mathcal{C}}_{1,1} \to \overline{\mathcal{M}}_{1,1}$ has trivial canonical bundle $\omega_C \cong \mathcal{O}_C$, so evaluation at the unique section $\sigma_1$ yields an isomorphism $\mathbb{E} = \pi_* \omega_\pi \xrightarrow{\sim} \sigma_1^* \omega_\pi = \mathbb{L}_1$, hence $\psi_1 = \lambda_1$ in $A^1(\overline{\mathcal{M}}_{1,1}, \mathbb{Q})$. Moreover, the discriminant $\Delta$ is a nowhere-vanishing section of $\mathbb{E}^{\otimes 12}$ over $\mathcal{M}_{1,1}$ with a simple zero at the unique boundary point $\Delta_{\mathrm{irr}}$ (equivalently, Mumford's divisor relation on $\overline{\mathcal{M}}_{1,1}$ reads $12\lambda_1 = [\Delta_{\mathrm{irr}}]$). Because the nodal rational curve at $\Delta_{\mathrm{irr}}$ carries the involution exchanging its two branches at the node (matching the generic elliptic involution $x \mapsto -x$ of order $2$ on every $(E, p)$), the stack degree of $[\Delta_{\mathrm{irr}}]$ is $\frac{1}{|\operatorname{Aut}|} = \frac{1}{2}$, yielding

$$\int_{\overline{\mathcal{M}}_{1,1}} \psi_1 = \frac{1}{12} \int_{\overline{\mathcal{M}}_{1,1}} [\Delta_{\mathrm{irr}}] = \frac{1}{12} \cdot \frac{1}{2} = \frac{1}{24}.$$

**Corollary.** Repeated application of the dilaton equation ($2g - 2 + k = k$ for $g = 1$) gives $\langle \tau_1^n \rangle_1 = \frac{(n - 1)!}{24}$ for every integer $n \ge 1$, and the string equation gives $\langle \tau_2 \tau_0 \rangle_1 = \langle \tau_1 \rangle_1 = \frac{1}{24}$.

## Depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)
- [Structure and generic $\mathbb{Z}/2$ stabilizer of $\overline{\mathcal{M}}_{1,1}$](../stable-curves-and-deligne-mumford/genus-one-moduli-stack-mbar-1-1.md)

## Proof depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)
- [Structure and generic $\mathbb{Z}/2$ stabilizer of $\overline{\mathcal{M}}_{1,1}$](../stable-curves-and-deligne-mumford/genus-one-moduli-stack-mbar-1-1.md)
- [Rational Picard group of $\overline{\mathcal{M}}_{g,n}$ and Mumford's divisor relation](../tautological-ring/picard-group-and-mumford-divisor-relation.md)
- [The dilaton equation for $\psi$-class intersection numbers](../tautological-ring/dilaton-equation-for-psi-classes.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, p. 253, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- D. Mumford, *Towards an enumerative geometry of the moduli space of curves*, in *Arithmetic and Geometry, Vol. II*, Birkhäuser, 1983, §5, pp. 304–307, [https://doi.org/10.1007/978-1-4757-9286-7_12](https://doi.org/10.1007/978-1-4757-9286-7_12).
- D. Zvonkine, *An introduction to moduli spaces of curves and their intersection theory*, in *Handbook of Teichmüller Theory, Volume III*, EMS, 2012, §2.3, pp. 687–688, [https://doi.org/10.4171/103-1/12](https://doi.org/10.4171/103-1/12).
