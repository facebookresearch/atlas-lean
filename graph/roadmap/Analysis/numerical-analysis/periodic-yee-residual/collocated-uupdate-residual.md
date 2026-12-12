# Collocated UUpdate Residual

On the periodic grid $j \in \{0, \dots, N - 1\}$ with $j^+ = (j + 1) \bmod N$, write $(D_+ w)_j = (w_{j^+} - w_j)/h$, with real division by zero equal to $0$. For fields $u, v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, real $h, c, \Delta t$ and a step $n$, let $U^n_j = u(n\Delta t, jh)$ and let $W_j = v((n + 1)\Delta t, jh)$ be the collocated samples of $v$. The $u$-update residual with collocated samples is $U^{n+1} - U^n - c\,\Delta t\, D_+ W$. It differs from the [u-update residual](u-update-residual.md) only in where $v$ is sampled.
