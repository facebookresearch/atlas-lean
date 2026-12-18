# Conservation laws of reaction networks

## Stoichiometric matrix

Fix finite species and reaction index sets $A$ and $J$. For each oriented reaction $j\in J$, let $a_{ij}$ and $b_{ij}$ be the nonnegative integer multiplicities of species $i\in A$ in its reactant and product complexes. The **stoichiometric matrix** $S\in\mathbb R^{A\times J}$ has dimensionless entries

$$
S_{ij}=b_{ij}-a_{ij}.
$$

Column $j$ is the [reaction vector](../kurtz-s-law-of-large-numbers-for-reaction-networ/reaction-vector.md) of this [network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md). A negative entry means net consumption in the chosen direction; a positive entry means net production. An entry can vanish even when the species occurs on both sides. These are stoichiometric numbers, not rates.

## Amount vector

At time $t$, the [species amount vector](../../amounts-and-stoichiometry/species-amount-vector.md) $n(t)$ has coordinates $n_i(t)\geq0$ measured in mol. In a homogeneous system of volume $V(t)>0$, $n_i(t)=V(t)c_i(t)$, where $c_i(t)$ is the amount concentration. An invariant of amounts need not be an invariant of concentrations when the volume changes.

## Closed-system implication

Let $I\subseteq\mathbb R$ be a time interval in seconds. Suppose $n$ is differentiable on $I$ (it suffices that it is continuous on $I$ and differentiable on its interior). Let $v(t)\in\mathbb R^J$ be the signed, system-wide reaction extent rates in mol/s, positive in the chosen reaction directions. Assume the closed-system balance $n'(t)=S v(t)$ at every interior time. This is a **model assumption** on the trajectory, not a conclusion about measured kinetics.

For any fixed, dimensionless $w\in\mathbb R^A$ with $w^{\mathsf T}S=0$, the weighted amount $w^{\mathsf T}n(t)$ is constant on $I$. Indeed,

$$
\frac{d}{dt}\bigl(w^{\mathsf T}n(t)\bigr)=w^{\mathsf T}n'(t)=(w^{\mathsf T}S)v(t)=0.
$$

The first equality differentiates a finite sum with constant weights. The [mean value theorem](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md) gives equal weighted amounts at any two times in $I$, including endpoints that belong to $I$, by continuity. For an empty or one-point interval there is no pair of distinct times to check. The conclusion does not require $v(t)=0$ or even $n'(t)=0$. If, at every endpoint that belongs to $I$, $n$ also has a one-sided derivative and the closed balance holds, this is the no-flow case of the [open elemental balance](../../amounts-and-stoichiometry/process-material-balances/open-elemental-balance.md).

## What changes with external flow?

In the [open elemental balance](../../amounts-and-stoichiometry/process-material-balances/open-elemental-balance.md), write $q(t)\in\mathbb R^A$ for the net boundary flow, inflow minus outflow, in mol/s. Substituting $n'=Sv+q$ still cancels the internal reactions, but leaves

$$
\frac{d}{dt}\bigl(w^{\mathsf T}n(t)\bigr)=w^{\mathsf T}q(t).
$$

It is the **zero-derivative step** that can fail, not the left-null identity or the mean value theorem. A nonzero flow with $w^{\mathsf T}q(t)=0$ throughout the interior still preserves this weighted amount. Conversely, a flow with nonzero projection at an interior time rules out constancy there on any neighborhood of that time.

## Related results

The results below are about concentrations, not amounts: the trajectory result is for a concentration trajectory on the whole real line, and the zero-derivative result holds at one time.

- [A steady box reactor has the left-null weighted totals of its inflow](box-reactor-steady-elemental-conservatio.md)
- [Reaction trajectories keep every left-null weighted total constant](reaction-evolution-preserves-elemental-t.md)
- [Left-null weighted totals have zero derivative under the rate law](stoichiometric-left-null-conserved.md)

## Sources

J. B. Rawlings and J. G. Ekerdt, [*Chemical Reactor Analysis and Design Fundamentals*](https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/CHEMREACFUN-book-2nd-edition-7th-printing.pdf), 2nd ed., 7th printing: §2.2, Eq. (2.7) and pp. 29–30 (the book's reaction-by-species matrix is $S^{\mathsf T}$); §2.4, Eq. (2.30) (production from reaction rates); §§4.1–4.2, Eqs. (4.1)–(4.6) (net boundary flow, accumulation, and the constant-volume specialization). Here $v$ is the volume-integrated reaction rate, not a rate per unit volume.

G. Strang and E. J. Herman, [*Calculus*, Volume 1](https://openstax.org/books/calculus-volume-1/pages/4-4-the-mean-value-theorem), OpenStax (2016), §4.4, Theorem 4.5 (Mean Value Theorem) and Theorem 4.6 (“Corollary 1: Functions with a Derivative of Zero”). Applied to the finite weighted sum, they give the interval conclusion from the assumed balance, endpoints included.
