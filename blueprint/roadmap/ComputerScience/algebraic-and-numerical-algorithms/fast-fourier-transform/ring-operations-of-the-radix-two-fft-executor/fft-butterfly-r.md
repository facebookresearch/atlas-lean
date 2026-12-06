# Ring operations of one FFT butterfly

For a commutative ring $R$, an element
$\omega \in R$, vectors $q, r \in R^m$, a state $(w, y)$ with $w \in R$ and $y \in R^{2m}$, and an
index $k < m$, this step returns the state that the FFT butterfly at $k$ returns, $(w \omega, y')$,
where $y'$ is obtained from $y$ by setting entry $k$ to $q_k + t$ and entry $k + m$ to $q_k - t$
for $t = w r_k$, at a time cost of $4$: the ring operations $w r_k$, $q_k + t$, $q_k - t$ and
$w \omega$.
