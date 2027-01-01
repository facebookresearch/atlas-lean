# Termination probability of the order-one doubling scheme

Let $p\in\mathbb Q$ with $0\le p\le 1$. Take the probabilistic recursion scheme with
start symbol $S:\mathtt{o}$ and one other non-terminal $F:\mathtt{o}\to\mathtt{o}$,
with rules

$$
S=F\,\mathtt{e}\oplus_1\Omega,\qquad F\,x=x\oplus_p F(F\,x).
$$

Here $\mathtt{e}$ terminates, $\Omega$ diverges and $\oplus_p$ chooses the left term with
probability $p$. This scheme has order one. Its termination probability is the least
$r\in[0,1]$ satisfying $r=p+(1-p)r^2$, namely

$$
\begin{cases}
p/(1-p),&0\le p<1/2,\\
1,&1/2\le p\le 1.
\end{cases}
$$

## Depends on

- [Probabilistic higher-order recursion schemes](probabilistic-termination/phors-scheme.md)
- [Binary rules for probabilistic recursion schemes](probabilistic-termination/phors-rule.md)
- [Order of a probabilistic higher-order recursion scheme](probabilistic-termination/phors-order.md)
- [Termination probability of a probabilistic higher-order recursion scheme](probabilistic-termination/phors-termination-probability.md)

## Proof depends on

- [Head rewriting in a probabilistic higher-order recursion scheme](probabilistic-termination/phors-head-step.md)
- [Weight of a choice word in a probabilistic higher-order recursion scheme](probabilistic-termination/phors-word-weight.md)
- [Termination probability of the binary branching grammar from tree cylinders](../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/probabilistic-context-free-grammars/termination-probability-of-a-binary-branching-grammar.md), with branching probability $1-p$.

## Expansion

Check the source for the two rules and the fixed point. The remaining correspondence is between
terminating choice words after the start step and finite ordered binary trees, with their weights.

## Sources

- N. Kobayashi, U. Dal Lago and C. Grellois, *On the Termination Problem for Probabilistic Higher-Order Recursive Programs*, Logical Methods in Computer Science **16**(4), Article 2 (2020), Example 2.3, p. 2:6, and Example 4.5, p. 2:20 (not read; unverified).
