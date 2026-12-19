# Recovering the multiplicative group of an affine curve’s function field

Let $U=C\setminus S$ be a smooth geometrically connected affine hyperbolic curve over a finite
field $k$, with $C$ smooth and proper and $S$ its nonempty boundary. Put $K=k(C)$ and
$\Pi=\pi_1^{\mathrm{\acute et}}(U)$. For a closed point $x$ of $C$, let $K_x$ be the completion
of $K$ at $x$ and $\mathcal O_x$ its valuation ring. Write $U^{\mathrm{cl}}$ for the closed
points of $U$.

The full arithmetic group $\Pi$ determines the Artin homomorphism

$$
\left(\bigoplus_{x\in U^{\mathrm{cl}}}K_x^\times/\mathcal O_x^\times\right)
\times\prod_{x\in S} K_x^\times\longrightarrow\Pi^{\mathrm{ab}},
$$

where $\Pi^{\mathrm{ab}}$ is the profinite abelianization. Here recovery means that an
isomorphism of arithmetic groups identifies the local factors and their maps to the
abelianizations. The factors map by local reciprocity followed by the maps from the
decomposition groups to $\Pi^{\mathrm{ab}}$. The diagonal map
identifies $K^\times$ with the kernel: it sends a function to its local classes on $U$ and its
actual local values in the completed fields at infinity. In particular this reconstruction keeps
the valuations $\operatorname{ord}_x:K^\times\to\mathbb Z$ at every closed point of $C$ and,
for each $x\in S$, the kernel of reduction from the units of the local ring of $C$ at $x$ to
the multiplicative group of its residue field.

## Depends on

- [Hyperbolic curves and their boundaries](hyperbolic-curves-and-isomorphism-conjecture.md)
- [The arithmetic and geometric fundamental groups](homotopy-exact-sequence-for-etale-fundamental-group.md)
- [Point decomposition groups in the full group](affine-etale-decomposition-groups.md)

## Proof depends on

- [Recovery of the decomposition groups](affine-etale-decomposition-groups.md)

## Expansion

Separate the local reciprocity description of the factors inside the abelianized decomposition
groups from the global reciprocity calculation of the kernel for a function field. In particular,
keep the local multiplicative group at every missing point, rather than dividing out its units.

## Sources

- Hiroaki Nakamura, Akio Tamagawa and Shinichi Mochizuki,
  [*The Grothendieck Conjecture on the Fundamental Groups of Algebraic Curves*](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Grothendieck%20Conjecture%20on%20the%20Fundamental%20Groups%20of%20Algebraic%20Curves.pdf),
  Sugaku 50 (1998), authors’ English text, §3.1, step (ii) and the start of step (iii), pp. 10–11.
