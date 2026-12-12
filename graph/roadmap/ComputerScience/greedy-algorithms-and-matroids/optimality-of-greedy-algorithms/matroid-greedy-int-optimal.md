# Greedy returns a maximum-weight basis

Let $M$ be a matroid on a type $\alpha$ with
ground set $E$, let $O$ be an oracle that accepts a finite set $A \subseteq \alpha$ exactly when
$A$ is independent in $M$, and let $w : \alpha \to \mathbb{Z}$ satisfy $w(x) \ge 0$ for every
$x \in E$. Let $L$ be a list in which an element of $\alpha$ occurs if and only if it lies in $E$,
in nonincreasing order of $w$ (whenever $a$ occurs before $b$ in $L$, $w(b) \le w(a)$), and let
$G$ be the set returned by the greedy algorithm with oracle $O$ on $L$. Then $G$ is a base of $M$,
and every finite independent set $I$ of $M$ satisfies $\sum_{x \in I} w(x) \le \sum_{x \in G} w(x)$.
