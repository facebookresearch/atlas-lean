# Decoding expressions and patterns

Fix a set of permitted filter classes. Take as inputs either one-symbol
Downward Algebra expressions, patterns in the fixed SPARQL fragment or
individual tests from the permitted classes. Let $E$ and $D$ be the
encoder and decoder for the chosen grammar. For every input $x$,
decoding $E(x)$ returns $x$. For every natural number $n$, if $D(n)$
returns $x$ then $E(x)=n$.

The following function of $n$ is primitive recursive in each case.

$$
n\longmapsto
\begin{cases}
0 & \text{if }D(n)\text{ fails},\\
1+E(x) & \text{if }D(n)\text{ returns }x.
\end{cases}
$$

## Depends on

- [Input codes for the Downward Algebra and SPARQL](../input-codes.md)

## Proof depends on

None.

## Expansion

Check that every recursive call decreases the code. Verify both inverse
laws and a primitive recursive validity test, including malformed subtrees,
the empty filter fragment and the distinction between a zero name code
and a zero tree code.

## Sources

The result is derived here from the linked coding conventions.
