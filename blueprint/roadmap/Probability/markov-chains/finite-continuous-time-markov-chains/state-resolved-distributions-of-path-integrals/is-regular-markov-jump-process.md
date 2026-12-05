# Is Regular Markov Jump Process

The continuous-time Markov jump process assumptions (A1)–(A2) of Miroshnikov–Steinrücken,
not the embedded discrete-time chain of successive states. On its finite discrete state space,
$X$ is jointly measurable with almost surely càdlàg paths. Its conservative rate matrix $Q(t)$
has nonnegative off-diagonal entries and every row sums to zero.
The entries are continuous in nonnegative time and uniformly bounded across times and states.
For each state $i$, the exit rate $q_i(t)=-Q_{ii}(t)$ is either identically zero (absorbing)
or positive for all $t$ with $\int_0^\infty q_i(r)\,dr=\infty$.

There is a transition matrix $P(s,t)$ with nonnegative rows of sum one for $0\le s\le t$;
its entries are measurable in the starting time. For every event $A$ in the natural filtration
of $X$ at $s$, the Markov law in terms of real-valued masses is

$$
\mu(A\cap\{X_s=i,X_t=k\})=\mu(A\cap\{X_s=i\})P_{ik}(s,t).
$$

With survival factor $S_i(s,r)=\exp(-\int_s^r q_i(u)\,du)$, the first-jump decomposition is

$$
P_{ik}(s,t)=\mathbf{1}_{i=k} S_i(s,t)
 +\int_s^t S_i(s,r)\sum_{\ell\ne i}Q_{i\ell}(r)P_{\ell k}(r,t)\,dr.
$$

The first term is no jump; the integral conditions on the first jump time and destination.
Neither law assumes an equation for a path integral. The underlying measure $\mu$ must be a
probability measure; the real-valued masses in the Markov law are then finite event masses.

## Sources

- Miroshnikov–Steinrücken, arXiv:1609.08880v5, Appendix A, (A1)–(A2); (A.12) gives the holding-time survival law used in the decomposition.
