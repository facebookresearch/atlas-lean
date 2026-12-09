# Referenced conductor system in a linear dielectric

A system of conductors at fixed potentials in a charge-free linear dielectric with symmetric permittivity, with potentials referred to zero at infinity or on a grounded enclosure; it defines the conductors' charges, the field energy and, when the unit-potential solutions exist, the capacitance matrix.

**Definition.** Let $n\ge1$ and let the conductors $K_1,\dots,K_n\subset\mathbb R^3$ be pairwise disjoint. Each $K_i$ is the closure of a nonempty bounded open set with $C^1$ boundary. In particular each contains a ball and has positive Newtonian capacity; an empty electrode or a set of zero capacity is not a conductor in this model. Fix one of two references:

- *(reference at infinity)* $\Omega=\mathbb R^3\setminus\bigcup_iK_i$;
- *(grounded enclosure)* a bounded open set $G\subset\mathbb R^3$ with $C^1$ boundary containing every $K_i$, and $\Omega=G\setminus\bigcup_iK_i$.

A *permittivity* is a $C^1$ map $\epsilon:\overline\Omega\to\mathbb R^{3\times3}$ with values symmetric matrices, bounded, and uniformly positive: $\eta\cdot\epsilon(x)\eta\ge c|\eta|^2$ for some $c>0$, all $x$ and all $\eta\in\mathbb R^3$. With reference at infinity it is required to equal $\epsilon_0 I$, $\epsilon_0>0$, outside some ball.

An *admissible potential* is a real $\varphi\in C^2(\Omega)\cap C^1(\overline\Omega)$ with

$$
\nabla\cdot(\epsilon\nabla\varphi)=0\ \text{in }\Omega,\qquad \varphi=V_i\ \text{on }\partial K_i\ (i=1,\dots,n),
$$

for constants $V=(V_1,\dots,V_n)\in\mathbb R^n$, the *conductor potentials*, and, for the reference at infinity, $\varphi(x)=O(|x|^{-1})$ and $\nabla\varphi(x)=O(|x|^{-2})$ as $|x|\to\infty$, or, for the grounded enclosure, $\varphi=0$ on $\partial G$. Its *charges* and *field energy* are

$$
Q_i=-\oint_{\partial K_i}\nu\cdot\epsilon\nabla\varphi\,dS,\qquad \mathcal E[\varphi]=\frac12\int_\Omega\nabla\varphi\cdot\epsilon\nabla\varphi\,dV,
$$

where $\nu$ is the unit normal on $\partial K_i$ pointing out of $K_i$, so $Q_i$ is the flux of the displacement $D=-\epsilon\nabla\varphi$ out of $K_i$. If for every $j$ there is an admissible potential $\varphi_j$ with conductor potentials the $j$-th unit vector $e_j$, the *capacitance matrix* is $C_{ij}=Q_i[\varphi_j]$, the charge on $K_i$ when $K_j$ is at unit potential and the other conductors are at the reference potential.

The reference fixes the additive constant of the potential: adding a constant to $\varphi$ violates the decay condition or the enclosure condition, so the conductor potentials, and with them $C$, are measured against the reference. Charges are free surface charges on the conductors; the dielectric carries no free charge.

## Remarks

The source's claims beyond the statement above. Green, Art. 4, treats a homogeneous medium: of the interior and exterior potentials, "each of them will satisfy LAPLACE's equation". The tensor equation $\nabla\cdot(\epsilon\nabla\varphi)=0$ of the definition generalises this. Green, Art. 4, also refers the potential to zero at infinity, and Art. 5 refers it to zero on a surface connected to the earth.

## Expansion

The decay conditions make $\nabla\varphi\cdot\epsilon\nabla\varphi=O(|x|^{-4})$, so $\mathcal E[\varphi]$ converges. Existence of the unit-potential solutions $\varphi_j$ is a separate exterior or bounded Dirichlet problem for a divergence-form elliptic operator and is not part of this definition; the capacitance matrix is defined only when they exist. A dielectric with interfaces across which $\epsilon$ jumps needs the weak form of the field equation and is outside this setting.

## Sources

- G. Green, *An Essay on the Application of Mathematical Analysis to the Theories of Electricity and Magnetism*, Nottingham, 1828; reprinted in *Journal für die reine und angewandte Mathematik* in three parts; read in arXiv:0807.0088v1 ([arXiv](https://arxiv.org/abs/0807.0088v1)), Articles 4 and 5 (potentials of charged conducting surfaces referred to zero at infinity and to bodies connected to the earth).
- J. C. Maxwell, *A Treatise on Electricity and Magnetism*, Volume 1, Clarendon Press, Oxford, 1873, Part I, Chapter III, Articles 86 and 87 (coefficients of potential and of induction), [Wikisource transcription](https://en.wikisource.org/wiki/A_Treatise_on_Electricity_and_Magnetism/Volume_1/Part_1/Chapter_3).
