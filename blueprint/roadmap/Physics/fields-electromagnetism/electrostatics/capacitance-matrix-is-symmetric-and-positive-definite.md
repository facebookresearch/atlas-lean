# The capacitance matrix is symmetric and positive definite

For a referenced conductor system in a linear dielectric with symmetric permittivity, the charges are $Q=CV$, the capacitance matrix satisfies $C_{ij}=C_{ji}$, and when the field region is connected $C$ is positive definite with field energy $\tfrac12V\cdot CV$.

**Theorem.** Consider a [referenced conductor system in a linear dielectric](referenced-conductor-system-in-a-linear-dielectric.md) for which the unit-potential solutions $\varphi_1,\dots,\varphi_n$ exist, and let $C$ be its capacitance matrix. Then:

1. every admissible potential $\varphi$ with conductor potentials $V$ has charges $Q=CV$ and field energy $\mathcal E[\varphi]=\tfrac12V\cdot CV$;
2. $C$ is symmetric: $C_{ij}=C_{ji}$ for all $i,j$;
3. if $\Omega$ is connected, $C$ is positive definite; then it is invertible, and the coefficients of potential $(C^{-1})_{ij}$, giving the conductor potentials in terms of the charges, are symmetric as well.

Item 2 says that the charge induced on $K_i$ by unit potential on $K_j$, all other conductors at the reference potential, equals the charge induced on $K_j$ by unit potential on $K_i$, whatever the shapes of the conductors and the arrangement of the dielectric. The matrix depends on the chosen reference: with a grounded enclosure the enclosure carries the charge $-\sum_iQ_i$, and $C$ describes the $n$ inner conductors only. The theorem says nothing about the signs of the off-diagonal entries, which need a maximum principle, nor about the existence of the $\varphi_j$, which is assumed.

## Depends on

- [Referenced conductor system in a linear dielectric](referenced-conductor-system-in-a-linear-dielectric.md)

## Proof depends on

- [Green's reciprocity theorem for conductors](green-reciprocity-theorem-for-conductors.md)
- [Referenced conductor system in a linear dielectric](referenced-conductor-system-in-a-linear-dielectric.md)

## Expansion

For item 1, $\chi=\varphi-\sum_jV_j\varphi_j$ is admissible with all conductor potentials zero, so reciprocity with $\psi=\chi$ gives $2\mathcal E[\chi]=0$, hence $\nabla\chi=0$, hence the charges of $\chi$ vanish and $Q=\sum_jV_jQ[\varphi_j]=CV$; the energy then follows from reciprocity with $\psi=\varphi$. Item 2 is reciprocity applied to $\varphi_j$ and $\varphi_i$: $C_{ij}=Q_i[\varphi_j]=\sum_kW_kQ_k$ with $W=e_i$, and $\sum_kV_kP_k=Q_j[\varphi_i]=C_{ji}$ with $V=e_j$. Item 3: $V\cdot CV=2\mathcal E\big[\sum_jV_j\varphi_j\big]>0$ for $V\ne0$ by the equality case of reciprocity. Uniqueness here comes from the energy identity itself; for the vacuum Laplacian on a bounded domain it is also the [uniqueness for the Dirichlet problem](../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md). The [field energy of a charge distribution](electrostatic-field-energy.md) is the corresponding statement for a free charge density in vacuum.

## Sources

- J. C. Maxwell, *A Treatise on Electricity and Magnetism*, Volume 1, Clarendon Press, Oxford, 1873, Part I, Chapter III, Articles 86–88 (coefficients of potential and of induction, the capacity of a conductor, and Theorem I on their reciprocal property), [Wikisource transcription](https://en.wikisource.org/wiki/A_Treatise_on_Electricity_and_Magnetism/Volume_1/Part_1/Chapter_3).
- G. Green, *An Essay on the Application of Mathematical Analysis to the Theories of Electricity and Magnetism*, Nottingham, 1828; reprinted in *Journal für die reine und angewandte Mathematik* in three parts; read in arXiv:0807.0088v1 ([arXiv](https://arxiv.org/abs/0807.0088v1)), Articles 3 and 6.
