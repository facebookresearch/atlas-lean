# Clipping the two sign cases of sine expressions

Let $f:\mathbb R\to\mathbb R$ be given by a finite expression formed from integer constants and the variable $x$ using addition, multiplication, and application of $\sin$. Such an $f$ is continuous. Let $\sigma(t)=\min(\max(t,0),1)$ be the clamp to the unit interval. If $f(x)>1$ for every $x\in\mathbb R$, then $\sigma(-f(x))=0$ for every $x\in\mathbb R$. If there are real numbers $x_-$ and $x_+$ with $f(x_-)<-1$ and $f(x_+)>1$, then there are real numbers $u<v$ such that $\sigma(-f(x))=1$ for every $x\in(u,v)$.

## Depends on

- [Clamping to the unit interval](../../../Probability/central-limit-theorems/donsker-s-invariance-principle/donsker-clamp.md)

## Proof depends on

None.

## Sources

- Bjorn Poonen, "Undecidable problems: a sampler", in Interpreting Gödel: Critical Essays, Cambridge University Press (2014), doi:10.1017/CBO9780511756306.015, arXiv:1204.0299v2, end of Section 9.1.3, p. 15, and Section 9.3, Remark 9.5, p. 16.
