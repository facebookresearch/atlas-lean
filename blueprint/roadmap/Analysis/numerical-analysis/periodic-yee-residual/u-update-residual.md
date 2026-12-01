# U Update Residual

On the periodic grid $j \in \{0, \dots, N - 1\}$ with $j^+ = (j + 1) \bmod N$, write $(D_+ w)_j = (w_{j^+} - w_j)/h$, with real division by zero equal to $0$. For fields $u, v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, real $h, c, \Delta t$ and a step $n$, let $U^n_j = u(n\Delta t, jh)$ and $V^n_j = v(n\Delta t - \Delta t/2, jh - h/2)$ be the exact samples, the second staggered by half a step in both time and space. The residual of the $u$ update on exact samples is $U^{n+1} - U^n - c\,\Delta t\, D_+ V^{n+1}$.
