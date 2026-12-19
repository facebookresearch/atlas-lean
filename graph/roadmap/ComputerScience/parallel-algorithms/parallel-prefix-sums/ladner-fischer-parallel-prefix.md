# Ladner–Fischer: parallel prefix computation

Ladner and Fischer constructed, for every $n$ and $k \ge 0$, prefix circuits with $n$ inputs, depth at most $\lceil \log_2 n \rceil + k$ and size at most $2(1 + 2^{-k}) n$, valid for every associative operation, so optimal-depth prefix computation is possible with linear size.

**Theorem (Ladner and Fischer, 1980).** Let $\circ$ be an associative binary operation on a set. A *prefix circuit* with $n \ge 1$ inputs $x_1, \dots, x_n$ is an acyclic circuit of two-input $\circ$-gates (each gate computes $a \circ b$ from two earlier values $a$, $b$) whose outputs are the $n$ prefixes $x_1 \circ x_2 \circ \cdots \circ x_i$, $1 \le i \le n$; its *size* is the number of gates and its *depth* the length of a longest input-to-output path, inputs having depth $0$. For every $n \ge 1$ and $k \ge 0$ there is a prefix circuit $P_k(n)$, correct for every associative operation, with depth at most $\lceil \log_2 n \rceil + k$ and size at most $2(1 + 2^{-k})\, n$; moreover the last output $x_1 \circ \cdots \circ x_n$ of $P_k(n)$ has depth at most $\lceil \log_2 n \rceil$. In particular, for $k = 0$ there are prefix circuits of depth $\lceil \log_2 n \rceil$ and size at most $4n$. The depth $\lceil \log_2 n \rceil$ is optimal for circuits computing the prefixes as formal products, that is, over the free semigroup on $x_1, \dots, x_n$ (equivalently, for circuits required to be correct for every associative operation): the last output depends on all $n$ inputs and every gate has two inputs. For a particular operation fewer gates or less depth may suffice; for example, for the left projection $a \circ b = a$ every prefix equals $x_1$ and no gates are needed.

## Expansion

The construction is recursive and maintains the stronger invariant that the last output of $P_k(n)$ has depth at most $\lceil \log_2 n \rceil$ for every $k$. For $P_0(n)$, $n \ge 2$, split the inputs into a left part of $\lceil n/2 \rceil$ and a right part of $\lfloor n/2 \rfloor$ inputs; compute the prefixes of the left part with $P_1(\lceil n/2 \rceil)$ and those of the right part with $P_0(\lfloor n/2 \rfloor)$, in parallel; then combine the last left output with every right output by one more level of gates. The left outputs have depth at most $\lceil \log_2 \lceil n/2 \rceil \rceil + 1 = \lceil \log_2 n \rceil$. Only the last left output is used in the final combination, and by the invariant its depth is at most $\lceil \log_2 \lceil n/2 \rceil \rceil = \lceil \log_2 n \rceil - 1$, while every right output has depth at most $\lceil \log_2 \lfloor n/2 \rfloor \rceil \le \lceil \log_2 n \rceil - 1$; so the combined outputs, including the new last output, have depth at most $\lceil \log_2 n \rceil$. (Bounding the left last output only by the general depth bound $\lceil \log_2 \lceil n/2 \rceil \rceil + 1$ of $P_1$ would give depth $\lceil \log_2 n \rceil + 1$, which is why the invariant is needed.) For $k \ge 1$, $P_k(n)$ multiplies adjacent pairs of inputs, applies $P_{k-1}$ to the pair products to obtain the even-indexed prefixes, and obtains the remaining prefixes with one more level of gates; the source arranges the pairing for odd $n$ so that the last output keeps depth at most $\lceil \log_2 n \rceil$. Solving the resulting recurrences for depth and size gives the bounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Associative operations, prefix computations, and circuits of two-input gates with their size and depth.
- The recursive constructions $P_0$ and $P_k$ ($k \ge 1$), including the treatment of odd $n$ in the pairing step.
- The invariant that the last output of $P_k(n)$ has depth at most $\lceil \log_2 n \rceil$, and the depth and size recurrences.
- The fan-in lower bound $\lceil \log_2 n \rceil$ on the depth of any circuit computing the formal product $x_1 \cdots x_n$ over the free semigroup.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. E. Ladner and M. J. Fischer, “Parallel Prefix Computation”, *Journal of the ACM* 27(4) (1980), 831–838, [doi:10.1145/322217.322232](https://doi.org/10.1145/322217.322232) (§2: the circuits $P_k(n)$, the depth bound $\lceil \log_2 n \rceil + k$, the size bound of the form $2(1 + 2^{-k})n$, and the depth of the last output).
