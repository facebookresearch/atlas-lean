# Coordinatewise AdaGrad iterates on a box

Let $I$ index the coordinates, let $l_i,r_i$
be real endpoints, and start at $x_0\in\mathbb R^I$. For a sequence of maps
$g_t:\mathbb R^I\to\mathbb R^I$, write $h_t=g_t(x_t)$. Let $\gamma,\varepsilon$ be real.
Set $S_{t,i}=\varepsilon+\sum_{s=0}^{t}h_{s,i}^2$.
The unprojected update is $y_{t,i}=x_{t,i}-\gamma h_{t,i}/\sqrt{S_{t,i}}$.
Then $x_{t+1,i}=\max(l_i,\min(r_i,y_{t,i}))$. For $l_i\le r_i$ this clamps to $[l_i,r_i]$.
The displacement before clamping is zero when $S_{t,i}\le 0$: division by zero and the square
root of a negative real are read as zero.

## Sources

- F. Orabona, *A Modern Introduction to Online Learning*, arXiv:1912.13213v10, §4.2.4, Algorithm 4.1. For a box with side lengths $D_i=r_i-l_i$, that algorithm uses coordinate steps $D_i/(\sqrt{2}\sqrt{\sum_{s=0}^{t}h_{s,i}^2})$ and skips a coordinate whose gradient is zero. Here the offset and common scale are parameters.
