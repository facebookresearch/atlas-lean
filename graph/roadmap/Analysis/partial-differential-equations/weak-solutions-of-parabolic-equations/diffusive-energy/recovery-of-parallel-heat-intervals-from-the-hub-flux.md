# Recovery of parallel heat intervals from the hub flux

At a common hub prescribe the temperature of finitely many homogeneous intervals. On branch $i$, with $0<x<L_i$ measured away from the hub, the heat equation is $c_i u_t=k_i u_{xx}$, where the capacity per unit length $c_i$, conductivity times area $k_i$, and length $L_i$ are positive. The remote end is either held at zero temperature (D) or insulated (N). There is no extra hub storage or flux. At parameter $s=z^2>0$, prescribe the separated hub signal $e^{st}$ and use the corresponding separated solution $e^{st}W_i(x)$ with $W_i(0)=1$. The observed normalized flux into all branches is

$$
 H(z)=-\frac1z\sum_i k_i W_i'(0).
$$

Equivalently this is the temperature-to-flux transfer coefficient at the real Laplace parameter $s$, divided by $\sqrt s$. The data are exact values on **any** known sequence $z_j\to+\infty$. Define the scaled length $\ell_i=L_i\sqrt{c_i/k_i}$ and weight $e_i=\sqrt{k_i c_i}$. Group the weights by length and end type, writing $D_\ell,N_\ell\ge0$ for the totals (zero if absent).

The data determine exactly one finite signed list of distinct positive lengths and nonzero coefficients $a_\ell$ such that

$$
 H(z)=\sum_\ell a_\ell\coth(\ell z),\qquad a_\ell=D_\ell-N_\ell+2N_{\ell/2}.
$$

The coefficient on the right is defined at **every** positive length, with zeros omitted from the list. Two families have the same observations if and only if these signed lists coincide, without any nonresonance assumption.

A proposed finite real signed list arises from nonnegative branch weights precisely under the following test. Partition its support by the equivalence $\ell' /\ell\in 2^{\mathbb Z}$. In each nonempty class start at its smallest listed length $b$ and write $a_j=a_{2^j b}$ for $0\le j\le m$ up to the largest listed length, filling gaps with zeros. Then **every weighted suffix** must satisfy

$$
 \sum_{i=j}^m 2^{j-i}a_i\ge0\qquad(0\le j\le m).
$$

For a passing list there is a unique grouped realization with $D^*_\ell N^*_\ell=0$ at every length. Every other grouped realization, and no other, has the form

$$
 N_\ell=N^*_\ell+h_\ell,\qquad D_\ell=D^*_\ell+h_\ell-2h_{\ell/2},
$$

where $h$ is any finitely supported nonnegative function on the positive lengths for which all displayed $D_\ell$ are nonnegative. These are statements about weights at scaled lengths: separate labels, the division of a weight among identical branches, and the individual physical parameters are not recovered. The empty signed list corresponds only to the empty grouped family.

## Depends on

- [The one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md): in the time-domain interpretation with zero initial temperature, transform the prescribed hub signal $g$ and the sum of the fluxes into the branches; at a positive real $s$ with $\widehat g(s)\ne0$ divide the latter transform by $\widehat g(s)\sqrt{s}$. The separated boundary problem above defines the same normalized coefficient without having to choose one particular time-domain input.

## Proof depends on

- [Anisotropic Fourier law of heat conduction and positive entropy production](../../../../Physics/thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/anisotropic-fourier-heat-conduction-and-entropy-production.md): in one dimension the current in the direction of increasing $x$ is $-k_i u_x$. Substitution of $u=e^{st}W$ gives $W''=\gamma^2 W$, $\gamma=z\sqrt{c_i/k_i}$. For the zero-temperature end, $W(x)=\sinh(\gamma(L_i-x))/\sinh(\gamma L_i)$; for the insulated end, $W(x)=\cosh(\gamma(L_i-x))/\cosh(\gamma L_i)$. These have the required hub value, and satisfy respectively $W(L_i)=0$ and $W'(L_i)=0$. Uniqueness follows by multiplying the homogeneous difference equation by the conjugate difference and integrating: the boundary terms vanish and the sum of the squared derivative norm and $\gamma^2$ times the squared norm is zero. Taking the derivative at the hub and dividing the flux by $z$ gives $e_i\coth(\ell_i z)$ and $e_i\tanh(\ell_i z)$ respectively. Conversely, every desired positive weight $e$ at scaled length $\ell$ can be realized, for instance with $c_i=k_i=e$ and $L_i=\ell$.
- [Laplace transform of a derivative](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md): for classical zero-initial inputs and solutions whose temperatures, time derivatives and first two spatial derivatives obey a uniform exponential bound on each closed interval, the transformed heat equation is $k_i\widehat u_{xx}=s c_i\widehat u$. Integration by parts in time gives the derivative rule for $s$ larger than the growth exponent.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): uniform exponential domination permits spatial differentiation inside the time integral: each spatial difference quotient is bounded using the supremum of the corresponding next derivative, times the integrable Laplace weight. The transformed hub value is $\widehat g(s)$, so uniqueness in the preceding boundary problem gives the claimed transfer interpretation. In what follows it suffices to use the separated response itself.

**Identification of the signed list.** The exponential definitions give $\tanh x=2\coth(2x)-\coth x$ for $x>0$. This yields the asserted coefficients by grouping terms. To see why no further ambiguity remains, consider a nonempty reduced signed sum with shortest length $b$. Its constant limit at infinity is $S=\sum a_\ell$. Since $\coth x-1=2e^{-2x}/(1-e^{-2x})$, finiteness and strict ordering of the reduced lengths imply

$$
 \lim_{z\to\infty}e^{2bz}(H(z)-S)=2a_b\ne0.
$$

In particular, on the observed sequence the centered values are eventually nonzero. First take $S=\lim_j H(z_j)$, then $b=-\lim_j \log|H(z_j)-S|/(2z_j)$ and $a_b=\tfrac12\lim_j e^{2bz_j}(H(z_j)-S)$. Subtract $a_b\coth(bz_j)$ **exactly** at every observed parameter, recompute the constant limit and repeat. A residual constant along a tail of the sequence must have empty reduced list, by the same leading-term argument, and hence is zero. This stops after finitely many steps for the stated model. Removing the entire function rather than just its first exponential removes all of that term’s harmonics, including those that coincide with the leading exponential of a longer interval. This proves recovery and both directions of the observational equivalence. It is a noiseless identification, not a claim of numerical stability.

**Which lists are realizable?** Along a class index all lengths by $2^jb$ with $j\in\mathbb Z$, writing $D_j,N_j$ for the grouped weights. The coefficient relation is equivalent to $D_j-N_j=a_j-2N_{j-1}$. With the incoming value $N_{j-1}$ fixed, the least nonnegative compatible value of $N_j$ is $[2N_{j-1}-a_j]_+$, where $[x]_+=\max(0,x)$. It forces $D_j=[a_j-2N_{j-1}]_+$; any other compatible pair at this step adds the same nonnegative number to both. Start below all nonzero coefficients with $N^*_{-1}=0$, setting the canonical values zero for negative indices, and perform this least-choice recursion up through $m$. It is monotone in the incoming $N$ for the outgoing $N$. Any finite nonnegative realization has $N_{-1}\ge0$ even if it uses lengths below $b$, so induction gives $N_j\ge N_j^*$ through $m$. Because $a_j=0$ past $m$, any $N_m>0$ would then force $N_{m+i}\ge2^iN_m$ for every $i>0$, impossible for a finite family. Thus $N_m^*=0$ is necessary, and is sufficient since the least-choice recursion then extends by zero.

Unrolling the recursion gives $N_m^*=\max(0,\max_{0\le j\le m}[-\sum_{i=j}^m 2^{m-i}a_i])$: at each step multiply all previous candidates by two, subtract the next coefficient, and also allow zero. Its vanishing is exactly the suffix test after division by $2^{m-j}$. The least-choice pair is disjoint at each length. A disjoint realization must make this very choice at each index, starting below the finitely many nonzero weights; zero coefficients with zero incoming weight give zero on both sides. This proves uniqueness even if unlisted shorter lengths were initially allowed. A class with no listed coefficients admits no nonzero finite family, since its largest positive $N$ would force a successor and without any $N$ there can be no $D$.

Finally the comparison $N\ge N^*$ (trivial wherever $N^*=0$) gives the nonnegative difference $h$. Subtract the two coefficient relations to obtain the displayed formula for $D$. Conversely any such $h$ preserves each coefficient, has finite support together with its doubled lengths, and yields a physical realization by the construction above. For instance a D branch of weight $2e$ at length $2\ell$ has exactly the same flux as one D and one N branch of weight $e$ each at length $\ell$. If only one end type is allowed in advance the ambiguity between types is absent: for D alone $D=a$, and for N alone the recurrence $N_j=2N_{j-1}-a_j$ started below the finite supports determines at most one list.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4, Example 1.4.5, (1.4.10)–(1.4.12), printed pp. 18–19, for the conductive heat flux, capacity and constant-coefficient heat equation. The finite-interval transfer formulas, recovery at resonant lengths, dyadic realizability test, and classification of all grouped branches are deductions here.
