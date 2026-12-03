# The ring of integers in terms of the discriminant

Let $K$ be a number field with
$[K : \mathbb{Q}] = 2$, let $D = \operatorname{disc} K$ and let $\delta \in K$ satisfy
$\delta^2 = D$. Then $x \in K$ lies in $\mathcal{O}_K$ (`integralClosure ℤ K`) if and only if
$x = a + b(D + \delta)/2$ for some $a, b \in \mathbb{Z}$.

This combines F. Keune, *Number Fields* (2023), Theorem 1.9, p. 7 ("The integers in Q(√m) are
the numbers a + b√m with a, b ∈ Z if m ≡ 2, 3 (mod 4) and in case m ≡ 1 (mod 4) the integers are
the numbers (a + b√m)/2 with a, b ∈ Z and a ≡ b (mod 2)") with Example 1.44, p. 21: if $D = m$
then $\delta = \pm\theta$ and $(D + \delta)/2 = (m - 1)/2 + (1 \pm \theta)/2$; if $D = 4m$ then
$\delta = \pm 2\theta$ and $(D + \delta)/2 = 2m \pm \theta$.
