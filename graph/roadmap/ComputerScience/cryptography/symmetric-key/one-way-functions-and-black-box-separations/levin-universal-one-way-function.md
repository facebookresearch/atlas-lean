# Levin's universal one-way function

Levin constructed an explicit function that is one-way if any one-way function exists, by running every short program on its input and tagging the output with the program.

**Theorem (Levin, 1987).** Fix a standard encoding of deterministic Turing machines by binary strings and a polynomial $t(n) = n^2$. On input $z \in \{0,1\}^n$ with $n \ge 2$, let $\ell = \lfloor \log_2 n \rfloor$, write $z = (d, x)$ with $d$ the first $\ell$ bits and $x$ the remaining $n - \ell$ bits, and define $F(z) = (d, U(d, x))$, where $U(d, x)$ is the output of the machine encoded by $d$ on input $x$ if it halts within $t(\lvert x \rvert)$ steps, and a fixed symbol otherwise. If any one-way function exists, then $F$ is weakly one-way: there is a polynomial $p$ such that for every probabilistic polynomial-time algorithm $A$ and all sufficiently large $n$, $\Pr_{z}[F(A(F(z))) = F(z)] \le 1 - 1/p(n)$ for $z$ uniform in $\{0,1\}^n$. Consequently the direct product of polynomially many independent copies of $F$ is a strongly one-way function whenever one-way functions exist, giving an explicit function that is one-way if and only if one-way functions exist at all.

## Expansion

If a one-way function exists, then by padding there is one, $g$, computable in time $t(m)$ on inputs of length $m$. Let $c$ be the length of the code $d_g$ of a machine computing $g$; for all $n$ with $\lfloor \log_2 n \rfloor \ge c$, pad $d_g$ to length $\ell$ in a way the encoding ignores, so that with probability $2^{-\ell} \ge 1/n$ the prefix $d$ of a uniform $z$ equals this padded code. On that event $F(z) = (d_g, g(x))$ with $x$ uniform, and any preimage returned by $A$ must begin with $d_g$, because the output carries $d$, so it gives a preimage of $g(x)$. If $A$ inverted $F$ with probability greater than $1 - 1/(2n)$, it would invert $g$ on a fraction at least $1/2$ of the event, contradicting one-wayness; so $p(n) = 2n$ works. The tag $d$ in the output is essential: without it, an inverter could explain an output by a different program, for example one that prints it. Yao's amplification then turns the weak one-way function into a strong one.

Key unstated prerequisites needed before this node is ready for formalization:

- Universal Turing machines with step-bounded simulation and a fixed encoding of machines.
- Weak and strong one-way functions and Yao's direct-product amplification.
- Padding arguments that make a one-way function computable in a fixed polynomial time.

## Depends on

- [One-way function families](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-function.md)

## Proof depends on

- [One-way function families](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-function.md)

## Sources

- L. A. Levin, "One way functions and pseudorandom generators", *Combinatorica* 7(4) (1987), 357–363, [https://doi.org/10.1007/bf02579323](https://doi.org/10.1007/bf02579323) (the universal one-way function).
- O. Goldreich, *Foundations of Cryptography: Basic Tools*, Cambridge University Press (2001), [https://doi.org/10.1017/cbo9780511546891](https://doi.org/10.1017/cbo9780511546891) (§2.4.1, universal one-way functions, with the tagged construction and its proof).
