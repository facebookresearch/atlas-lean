# Constructing an involution from a self-inverse antihomomorphism

Let $R$ be a unital semiring. Suppose $u:R\to R$ preserves addition, zero and one, reverses products, and satisfies $u(u(x))=x$ for every $x\in R$. Regard $u$ as a semiring homomorphism $R\to R^{\mathrm{op}}$, where the opposite semiring reverses multiplication. Then $u$ defines an involution of $R$. Its forward map sends $x$ to $u(x)$ regarded in $R^{\mathrm{op}}$; its inverse sends $y$ in $R^{\mathrm{op}}$ to $u(y)$ regarded in $R$. No independent bijectivity hypothesis is needed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingInvo.mk'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingInvo.lean#L86 "RingInvo.mk'").
