# Bellantoni–Cook safe-recursion function algebra

Bellantoni and Cook described the polynomial-time functions without mentioning polynomials or machines. Their function algebra splits the arguments of each function into normal and safe ones, and allows recursion only on normal arguments with the recursive value used only in safe position.

Functions act on natural numbers, read in binary. A function is written $f(\tilde x; \tilde y)$, the arguments $\tilde x$ before the semicolon being *normal* and those after it *safe*.

**Definition.** $\mathrm{BC}$ is the smallest class of functions containing the initial functions

- the constant $0(;)$, a $0$-ary function;
- the projections $\pi^{m,n}_j(x_1, \dots, x_m; x_{m+1}, \dots, x_{m+n}) = x_j$ for $1 \le j \le m+n$;
- the successors $S_i(; x) = 2x + i$ for $i = 0, 1$;
- the predecessor $P(; x) = \lfloor x/2 \rfloor$;
- the conditional $\operatorname{cond}(; a, b, c) = b$ if $a$ is even and $c$ otherwise;

and closed under the following two schemes.

1. *Safe composition*: from $h$ with $m$ normal and $n$ safe arguments, $g_1, \dots, g_m$ with only normal arguments, and $h_1, \dots, h_n$, form

$$
f(\tilde x; \tilde y) = h\big(g_1(\tilde x;), \dots, g_m(\tilde x;);\ h_1(\tilde x; \tilde y), \dots, h_n(\tilde x; \tilde y)\big).
$$

2. *Safe recursion on notation*: from $g$, $h_0$ and $h_1$, form $f$ by

$$
f(0, \tilde x; \tilde y) = g(\tilde x; \tilde y), \qquad f(S_i(z), \tilde x; \tilde y) = h_i\big(z, \tilde x; \tilde y, f(z, \tilde x; \tilde y)\big) \quad \text{if } S_i(z) > 0,
$$

for $i = 0, 1$.

Only normal arguments can be substituted from the result of a function with no safe arguments, and the recursive value $f(z, \tilde x; \tilde y)$ enters $h_i$ in a safe position. Hence a value computed by recursion can never drive a further recursion. This is what keeps the class inside polynomial time. On safe arguments the initial functions change the length of the binary representation by at most an additive constant.

## Depends on

None.

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoret. Comput. Sci. 318 (2004) 197–223, publisher's version deposited in the Oxford University Research Archive](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), [doi:10.1016/j.tcs.2003.10.017](https://doi.org/10.1016/j.tcs.2003.10.017): Section 1, the rules defining BC (p. 198) and Convention 2 on numbers and strings (p. 199).
