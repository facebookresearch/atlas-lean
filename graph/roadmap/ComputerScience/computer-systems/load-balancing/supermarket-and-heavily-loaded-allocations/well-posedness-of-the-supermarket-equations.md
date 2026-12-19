# Well-posedness of the supermarket equations on summable profiles

Fix $0<\lambda<1$ and an integer $d\ge2$. Given any initial profile
$a\in Y$ and any finite $T>0$, there is a unique solution $q:[0,T]\to Y$
of the supermarket mean-field equations with $q(0)=a$. In coordinates, with
$q_0(t)=1$, the equations are

$$
q_i'(t)=\lambda\bigl(q_{i-1}(t)^d-q_i(t)^d\bigr)
          -\bigl(q_i(t)-q_{i+1}(t)\bigr),\qquad i\ge1.
$$

Here the endpoint convention is to take derivatives from within the interval.
The initial profile need not have finite support.

## Depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)
- [Summable occupancy profiles for the supermarket model](summable-supermarket-occupancy-profiles.md)

## Proof depends on

- [Lipschitz bound for the supermarket drift](lipschitz-bound-for-the-supermarket-drift.md)

## Expansion

Supply the Picard argument on the profile space. In particular, justify existence
within $Y$: a solution must preserve the order and bounds on the coordinates and
remain summable on every finite interval. The hypothesis in
[Global existence and uniqueness for globally Lipschitz ODEs](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)
concerns a field on the entire Banach space, not just on $Y$.

## Sources

- D. Rutten and D. Mukherjee, [*Load Balancing Under Strict Compatibility Constraints*](https://www.debankur-mukherjee.com/publication/rm20), *Mathematics of Operations Research*, Articles in Advance (2022), §2, pp. 5–6 (state space), §3.1, Theorem 1, (3), p. 8 (unique solution), and §4.1, Remark 9, p. 10 (Lipschitz criterion).
- M. Mitzenmacher, [*The Power of Two Choices in Randomized Load Balancing*](https://www.eecs.harvard.edu/~michaelm/postscripts/tpds2001.pdf), *IEEE Transactions on Parallel and Distributed Systems* 12(10) (2001), §2.1, (1) and the discussion of Picard approximation, p. 1096, and Appendix, Lemma 4, p. 1103.
