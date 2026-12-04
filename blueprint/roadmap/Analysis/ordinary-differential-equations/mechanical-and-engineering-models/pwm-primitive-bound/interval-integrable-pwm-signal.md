# Interval Integrable pwm Signal

For real $\varepsilon$, a duty function $d : \mathbb{R} \to \mathbb{R}$ and real $t$, let $k = \lfloor t / \varepsilon \rfloor$, with real division by zero equal to $0$, and let the left-endpoint-sampled PWM signal be $s(t) = 1$ if $t - k\varepsilon < d(k\varepsilon)\,\varepsilon$ and $s(t) = 0$ otherwise. For all finite real endpoints $a, b$, the signal $s$ is interval integrable between $a$ and $b$: it is measurable and takes values in $[0, 1]$. No regularity of $d$ is required.
