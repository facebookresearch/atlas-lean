# Greedy wins at every threshold

Let $M$ be a matroid on a type $\alpha$, let $O$ be an
oracle that accepts a finite set $A \subseteq \alpha$ exactly when $A$ is independent in $M$,
let $\beta$ be a linear order, let $w : \alpha \to \beta$ and let $L$ be a list in nonincreasing
order of $w$. Let $G$ be the set returned by the greedy algorithm with oracle $O$ on $L$. Then
for every finite independent set $I$ of $M$ whose elements all occur in $L$ and every
$r \in \beta$, the number of $x \in I$ with $r \le w(x)$ is at most the number of $x \in G$ with
$r \le w(x)$.
