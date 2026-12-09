# Geselowitz boundary integral equations for piecewise-homogeneous conductors

In a piecewise-homogeneous head conductor, the electric potential on every conductivity interface and the exterior magnetic field are determined solely by the infinite-medium primary fields plus surface integrals over the interfaces.

**Theorem (Geselowitz 1967, 1970).** Let $\Omega = \bigcup_{l=1}^L \Omega_l \subset \mathbb{R}^3$ be partitioned into nested smooth compartments with constant conductivities $\sigma_l > 0$ ($\sigma_{L+1} = 0$ outside $\Omega$), separated by closed $C^2$ interfaces $S_1, \dots, S_L$ with outward unit normals $n(r')$ and inner/outer conductivities $\sigma_j^-, \sigma_j^+$. Let $J^p$ be a smooth primary current supported strictly inside a compartment of conductivity $\sigma_0 > 0$, with infinite-homogeneous-medium potential $V_\infty$ and magnetic field $B_\infty$. Then:

1. **Electric boundary integral equation:** For every $k \in \{1, \dots, L\}$ and $r \in S_k$,

$$
\frac{\sigma_k^- + \sigma_k^+}{2}\,V(r) = \sigma_0 V_\infty(r) - \frac{1}{4\pi}\sum_{j=1}^L (\sigma_j^- - \sigma_j^+)\int_{S_j} V(r')\,\frac{(r - r') \cdot n(r')}{\|r - r'\|_2^3}\,dS(r').
$$

2. **Magnetic Geselowitz formula:** For every exterior observation point $r \in \mathbb{R}^3 \setminus \overline{\Omega}$,

$$
B(r) = B_\infty(r) - \frac{\mu_0}{4\pi}\sum_{j=1}^L (\sigma_j^- - \sigma_j^+)\int_{S_j} V(r')\,n(r') \times \frac{r - r'}{\|r - r'\|_2^3}\,dS(r').
$$

## Depends on

- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md)

## Proof depends on

- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md)
- [Existence and uniqueness of the quasistatic EEG potential up to reference](eeg-poisson-uniqueness-up-to-reference.md)
- [The Biot–Savart law from the vector potential of a steady current](../../../Physics/fields-electromagnetism/magnetostatics-and-induction/biot-savart-law.md)

## Expansion

Decompose into four sub-lemmas: (1) Green's second identity applied to $V(r')$ and the Newtonian fundamental solution $1/(4\pi\|r - r'\|_2)$ on each compartment $\Omega_l$; (2) continuity of $V$ and normal current $\sigma \partial_n V$ across every interface $S_j$; (3) the interior/exterior double-layer potential jump relation on smooth surfaces giving the average factor $(\sigma_k^- + \sigma_k^+)/2$; (4) integration by parts of the volume-current Biot–Savart integrand $-\sigma \nabla' V(r') \times \nabla'(1/\|r - r'\|_2) = -\sigma \nabla' \times (V(r') \nabla'(1/\|r - r'\|_2))$ using the vector Stokes/divergence theorem on each compartment.

## Sources

- D. B. Geselowitz, "On bioelectric potentials in an inhomogeneous volume conductor", *Biophysical Journal* 7(1) (1967), 1–11, [doi:10.1016/S0006-3495(67)86571-8](https://doi.org/10.1016/S0006-3495(67)86571-8).
- D. B. Geselowitz, "On the magnetic field generated outside an inhomogeneous volume conductor by internal current sources", *IEEE Transactions on Magnetics* 6(2) (1970), 346–347, [doi:10.1109/TMAG.1970.1066765](https://doi.org/10.1109/TMAG.1970.1066765).
- J. Sarvas, "Basic mathematical and electromagnetic concepts of the biomagnetic inverse problem", *Physics in Medicine and Biology* 32(1) (1987), 11–22, Equations (7)–(10), [doi:10.1088/0031-9155/32/1/004](https://doi.org/10.1088/0031-9155/32/1/004).
