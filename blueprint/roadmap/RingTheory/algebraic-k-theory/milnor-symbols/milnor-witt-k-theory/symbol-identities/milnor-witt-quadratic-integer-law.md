# Quadratic integer identities in Milnor–Witt K-theory

Let $F$ be a field. Write $V=\langle-1\rangle$ in $K_0^{MW}(F)$, $q_m=m_\epsilon$ for the quadratic integer, and $B=[-1]$ in $K_1^{MW}(F)$. For all integers $m,n$,

$$
q_{m+n}=q_m+q_n+(V-1)q_mq_n,\qquad
1+(V-1)q_m=V^m,\qquad
(q_m-q_m^2)B=0.
$$

## Proof sketch

Put $h=1+V$. The identities $V^2=1$ and $Vh=h$ give $q_{2a+e}=ah+e$ for all $a\in\mathbb Z$ and $e\in\{0,1\}$, including negative indices by $q_{-r}=-Vq_r$. Write $m=2a+e$ and $n=2b+f$. Since $(V-1)h=0$, the right side of the first identity is $(a+b)h+e+f+(V-1)ef$. For $e=f=1$, the last three terms equal $h$; otherwise they equal $e+f$. This is $q_{m+n}$. The same relation $(V-1)h=0$ gives the second identity by parity. Finally, $hB=0$ follows from $[1]=[-1]+\langle-1\rangle[-1]$ and $[1]=0$. Hence $q_mB=eB$ and $q_m^2B=e^2B=eB$.

## Depends on

- [Quadratic integer coefficients](milnor-witt-quadratic-integer.md)

## Proof depends on

- [The Milnor–Witt square-class action](milnor-witt-square-class-action.md)

## Sources

- Morel, *A¹-Algebraic Topology over a Field* — [author copy](https://www.math.lmu.de/~morel/Prepublications/A1TopologyLNM.pdf#page=69), Lemma 2.16, proof of the first and second defining relations, pp. 69–70: explicitly $q_m^2[-1]=q_m[-1]$ and $q_m+q_n+(\langle-1\rangle-1)q_mq_n=q_{m+n}$. Lemma 2.14, p. 67, gives the all-integer power formula, and Lemma 2.5, pp. 62–63, gives $\langle a\rangle=1+\eta[a]$ and multiplicativity, so $1+(V-1)q_m=1+\eta[(-1)^m]=V^m$.
- Morel, *A¹-Algebraic Topology over a Field*, Lecture Notes in Mathematics 2052 (2012) — [published book](https://doi.org/10.1007/978-3-642-29514-0).
