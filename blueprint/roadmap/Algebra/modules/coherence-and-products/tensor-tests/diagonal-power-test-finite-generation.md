# A diagonal scalar-power preimage detects finite generation

For a commutative ring $R$ and $R$-module $M$, if $d=(x)_{x\in M}\in M^M$ belongs to the image of $\chi_M^M$, then $M$ is finitely generated.

## Proof sketch

Write a preimage of $d$ as $\sum_{j=1}^n m_j\otimes a_j$. Evaluation at $x\in M$ gives $x=\sum_j a_j(x)m_j$. These finitely many $m_j$ generate $M$, including the zero-module case.

## Depends on

- [The scalar-power tensor comparison](scalar-power-tensor-comparison.md)
- [fg](../../../../RingTheory/modules/finitely-generated-module.md)

## Proof depends on

- [Every tensor has a finite pure-tensor sum](finite-pure-tensor-sum.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21163), 059J(4)⇒(1), diagonal-element proof. The complete source passage and the explicit deduction above supply the proof.
