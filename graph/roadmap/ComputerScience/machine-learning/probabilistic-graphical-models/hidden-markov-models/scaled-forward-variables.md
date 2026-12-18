# Scaled forward variables of a hidden Markov model

Let a normalized hidden Markov model have a finite nonempty state set $S$
and a finite nonempty observation alphabet $O$. Write $\pi(s)$ for the initial probability of
state $s$, $a(r,s)$ for the probability of moving from $r$ to $s$, and
$b(s,x)$ for the probability of emitting $x\in O$ in state $s$. These
are nonnegative real numbers. The entries of $\pi$ sum to one, as does
each row of $a$ and $b$.

Fix observations $x_0,\ldots,x_t\in O$ with $t\ge 0$ an integer. For each
state $s\in S$, the weight before normalization is

$$
\bar\alpha_0(s)=\pi(s)b(s,x_0),\qquad
\bar\alpha_u(s)=b(s,x_u)\sum_{r\in S}\hat\alpha_{u-1}(r)a(r,s)
\quad(1\le u\le t).
$$

At each step $u$ starting at zero, the normalizer is
$c_u=\sum_{s\in S}\bar\alpha_u(s)$. For $c_u>0$, the scaled forward
variable passed to the next step is

$$
\hat\alpha_u(s)=\frac{\bar\alpha_u(s)}{c_u}.
$$

The recursion uses this quotient only while all normalizers through
step $u$ are positive.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Hidden Markov model](hmm.md)
- [Normalized hidden Markov model](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md)

## Sources

- M. Stamp, [*A Revealing Introduction to Hidden Markov Models*](https://www.cs.sjsu.edu/~stamp/RUA/HMM.pdf#page=11), San Jose State University, 12 April 2021, §4.1, (8) and steps 1–2, p. 7, §6, p. 11, and §7, steps 1–2, pp. 13–14. Stamp multiplies by the reciprocal of the normalizer used here.
- C. M. Bishop, [*Pattern Recognition and Machine Learning*](https://www.microsoft.com/en-us/research/wp-content/uploads/2006/01/Bishop-Pattern-Recognition-and-Machine-Learning-2006.pdf#page=647), Springer, 2006, §13.2.1, (13.22), §13.2.2, (13.37), and §13.2.4, (13.55)–(13.59) and the paragraph after (13.59). Bishop numbers the first observation one rather than zero.
