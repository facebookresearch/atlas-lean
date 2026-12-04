# Entropy of a q-ary symmetric law

Let $\alpha$ be a finite alphabet with $q$ letters, let
$a_0 \in \alpha$ and let $r$ be a probability mass function with $r(a_0) = 1 - p$ and
$r(a) = p / (q - 1)$ for every $a \neq a_0$. Then the Shannon entropy of $r$ in bits is
$H_q(p) / \ln 2$, where $H_q(p) = p \ln (q - 1) - p \ln p - (1 - p) \ln (1 - p)$ is Mathlib's
q-ary entropy function in nats.
