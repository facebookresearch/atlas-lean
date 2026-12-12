# Grover search with a known marked count

Let $N=2^n$ for a nonnegative integer $n$. Suppose $x\in\{0,1\}^N$ has exactly $t$
marked indices (those with $x_i=1$), where $1\le t\le N$ and $t$ is known. Prepare the
uniform state $|U\rangle=N^{-1/2}\sum_{i=0}^{N-1}|i\rangle$. Set

$$
\theta=\arcsin\sqrt{t/N},\qquad k=\left\lfloor\frac{\pi}{4\theta}\right\rfloor .
$$

Apply $k$ one-query Grover iterates and measure in the computational basis. The number
of phase queries before measurement is $k\le (\pi/4)\sqrt{N/t}$, and the probability of
measuring a marked index is

$$
\sin^2((2k+1)\theta)\ \ge\ \max\{1-t/N,\ t/N\}.
$$

This includes $t=N$: no iterate is performed, and every measurement outcome is marked.

## Depends on

- [The one-query Grover iterate](one-query-iterate.md)
- [Uniform amplitude vector](../uniform-amplitude.md)
- [Grover angle](../grover-angle.md)
- [Standard Grover iteration count](../floor-iterations.md)
- [Probability of the marked outcomes](../marked-probability.md)

## Proof depends on

- [The query iterate on real amplitudes](real-amplitude-action.md)
- [Exact success probability of Grover search](../marked-probability-grover-iterate-unifor.md) (when both the marked and unmarked sets are nonempty)
- [Amplitude amplification](../../amplitude-amplification.md) (the known-success-probability bound)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §7.2, pp. 54–56, for the rotations, measurement probability and query bound; §7.3, p. 57, for the specialization of amplitude amplification to the uniform state.
- G. Brassard, P. Høyer, M. Mosca and A. Tapp, “Quantum amplitude amplification and estimation,” *Contemporary Mathematics* **305** (2002), 53–74; [arXiv:quant-ph/0005055v1](https://arxiv.org/pdf/quant-ph/0005055v1), §2, equation (8), its endpoint discussion, and Theorem 2 with initial success probability $a=t/N$.
