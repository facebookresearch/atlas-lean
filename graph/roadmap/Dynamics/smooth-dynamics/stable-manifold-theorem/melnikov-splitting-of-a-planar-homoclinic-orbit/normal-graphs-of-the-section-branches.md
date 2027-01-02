# Smooth section branches are local graphs along the normal lines

Let $U\subseteq\mathbb R^2$ be open, let $f:U\to\mathbb R^2$ be smooth, and let $q:I\to U$ solve $q'(s)=f(q(s))$ on an open interval $I$. Fix $s_0\in I$ with $f(q(s_0))\ne0$. Let $b^+$ and $b^-$ be jointly $C^2$ maps into $U$ defined near $(s_0,0)$, with $b^+(r,0)=b^-(r,0)=q(r)$ for $r$ near $s_0$. Write $J(x_1,x_2)=(-x_2,x_1)$. There exist open intervals $I_0,J_0$ with $s_0\in I_0\subseteq J_0\subseteq I$ and a number $\eta>0$ such that both maps are defined on $J_0\times(-\eta,\eta)$. For every $s\in I_0$, $|\varepsilon|<\eta$, and either sign, exactly one $r\in J_0$ satisfies $b^\pm(r,\varepsilon)\in q(s)+\mathbb R Jf(q(s))$. The intersection with that parametrized local arc has the form $q(s)+u^\pm(s,\varepsilon)Jf(q(s))$, where $u^\pm$ are jointly $C^2$ and $u^\pm(s,0)=0$. The signed displacement, defined as the Euclidean scalar product of $Jf(q(s))$ with the minus-arc intersection minus the plus-arc intersection, is $\|f(q(s))\|^2(u^-(s,\varepsilon)-u^+(s,\varepsilon))$.

## Depends on

- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Sources

- Gerald Teschl, Ordinary Differential Equations and Dynamical Systems, AMS Graduate Studies in Mathematics 140 (2012), author-hosted April 2012 preliminary version, https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf, §13.3, p. 335, normal-line intersections in (13.13), and p. 336, opening paragraph.
