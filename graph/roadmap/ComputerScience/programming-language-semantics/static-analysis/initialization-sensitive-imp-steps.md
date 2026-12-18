# Small steps of IMP with uninitialized variables

A configuration $(c,s)$ pairs an IMP command $c$ with a partial integer state
$s$. Define $\to$ as the least relation on configurations with the following
rules. Here $d,c'$ are commands, $s'$ is a state, $x$ a variable, $a$ an
arithmetic expression and $b$ a Boolean expression.

- If arithmetic evaluation gives $E_s(a)=n$ for an integer $n$, then
  $(x:=a,s)\to(\mathtt{skip},s[x\mapsto n])$.
- $(\mathtt{skip};d,s)\to(d,s)$.
- If $(c,s)\to(c',s')$, then $(c;d,s)\to(c';d,s')$.
- A conditional with guard $b$, then branch $c$ and else branch $d$ steps
  to $(c,s)$ when $B_s(b)$ returns true and to $(d,s)$ when it returns false.
- A loop $w=\mathtt{while}\ b\ \mathtt{do}\ c$ steps in state $s$ to the
  conditional with guard $b$, then branch $(c;w)$ and else branch
  $\mathtt{skip}$, leaving $s$ unchanged.

A failed evaluation gives no assignment or conditional step.
Write $\to^*$ for zero or more steps.

## Depends on

- [Syntax and variable occurrences for definite initialization](initialization-sensitive-imp-syntax.md)
- [Arithmetic evaluation with uninitialized variables](arithmetic-evaluation-with-uninitialized-variables.md)
- [Boolean evaluation with uninitialized variables](boolean-evaluation-with-uninitialized-variables.md)

## Sources

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, 2014; revised version of January 21, 2026, §§10.1.2–10.1.3, pp. 149–151, Figure 10.2.
- T. Nipkow and G. Klein, [*Concrete Semantics*](https://concrete-semantics.org/imp.pdf), companion theories, 21 January 2026, §9.6, pp. 62–63.
