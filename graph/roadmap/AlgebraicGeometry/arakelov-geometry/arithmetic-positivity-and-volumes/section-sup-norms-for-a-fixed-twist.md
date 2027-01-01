# Adelic section norms for powers with a fixed twist

Let $X$ be a projective variety over $\mathbb Q$, and $L,M$ line bundles with continuous, bounded, Galois-invariant metrics at each place. For some positive integer $N$, take a common projective model $\mathcal X$ over $\mathbb Z[1/N]$ with line bundles $\mathcal L,\mathcal M$ restricting to $X,L,M$ on the generic fiber. At $p\nmid N$ use the model metrics: for a point over a finite extension of $\mathbb Q_p$, a generator of the line pulled back to its valuation ring along the extended point has norm one. Use $|p|_p=p^{-1}$ and the usual absolute value at infinity.

For $n\ge0$ put $V_n=H^0(X,L^{\otimes n}\otimes M)$. The section sup norm of $s\in V_n\otimes_{\mathbb Q}\mathbb Q_v$ is

$$
\|s\|_{v,\sup}=\sup_{x\in X(\overline{\mathbb Q}_v)}
\|s(x)\|_{v,L^{\otimes n}\otimes M},
$$

where $\overline{\mathbb Q}_v$ denotes an algebraic closure of the completion, using $\mathbb C$ at infinity. For nonzero local frames $e,h$ of $L,M$ at $x$, the norm of $c e^{\otimes n}\otimes h$ is $|c|_v\|e\|_v^n\|h\|_v$. The twist contributes one factor, including at $n=0$. The integral sections are the rational sections of norm at most one at every finite place; a strictly small integral section has norm less than one at infinity.

## Depends on

- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Adelic line bundles](../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/equidistribution-and-bogomolov-conjecture/adelic-line-bundles-and-their-heights.md): the common model convention over the rationals.
- [Global norm on a rational vector space](global-norm-on-a-rational-vector-space.md)

## Proof depends on

- None beyond the statement prerequisites; these are the section norm conventions.

## Expansion

Check the source for the metric and model conventions. To apply the global norm formalism, verify the lattice description of the sup norm at good primes separately from the definition.

## Sources

- Shouwu Zhang, *Positive Line Bundles on Arithmetic Varieties*, Journal of the American Mathematical Society 8 (1995), 187–221.
