# Accuracy of the CFN estimator for short leaf distances

Fix $\varepsilon>0$, $M>0$, and $\gamma>3$. There are constants $c,C>0$ depending only on $\varepsilon,M,\gamma$ with the following property. Let $T$ be a finite unrooted tree with $n\ge2$ leaves and every internal vertex of degree three, equipped with a CFN law whose edge lengths satisfy $0\le d(e)\le g<\ln(2)/4$ for some $g>0$. For distinct leaves $u,v$, let $d(u,v)$ be the sum of edge lengths on their unique connecting path. From $k\ge1$ independent leaf characters, denote the spins at these leaves in character $t$ by $\sigma_u^{(t)}$ and $\sigma_v^{(t)}$. Put $A=k^{-1}\sum_{t=1}^k\sigma_u^{(t)}\sigma_v^{(t)}$, and let $\widehat d(u,v)=-\tfrac12\ln A$ if $A>0$ and $\widehat d(u,v)=+\infty$ otherwise. If $d(u,v)<M$ and $k\ge c\ln n$, then

$$
\Pr\bigl(d(u,v)-\varepsilon<\widehat d(u,v)<d(u,v)+\varepsilon\bigr)\ge 1-Cn^{-\gamma}.
$$

## Depends on

- [The CFN probability law on a tree](cfn-tree-law.md)

## Proof depends on

None.

## Sources

- C. Daskalakis, E. Mossel and S. Roch, Evolutionary trees and the Ising model on the Bethe lattice: a proof of Steel's conjecture, Probab. Theory Related Fields 149 (2011), 149–189, arXiv:math/0509575v3, Section 1.3 and Section 3, Definition 3.1, Eq. (6) and Proposition 3.2.
