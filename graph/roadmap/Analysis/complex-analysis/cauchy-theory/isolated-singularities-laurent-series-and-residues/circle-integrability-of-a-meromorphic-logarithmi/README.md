# Circle integrability of a meromorphic logarithmic norm

Let $E$ be a complex normed space, $c\in\mathbb C$ and $R\in\mathbb R$. If $f:\mathbb C\to E$ is meromorphic at each point of the circle $|z-c|=|R|$, then $\theta\mapsto\log\|f(c+Re^{i\theta})\|$ is integrable over a full turn, with the real logarithm assigned value zero at zero. Here $\theta$ is a real angle running from $0$ to $2\pi$, with Lebesgue measure; $i^2=-1$.

## Idea

Near a zero or pole of finite order, the singular part of the logarithm is a multiple of a logarithmic distance. Its pointwise size can diverge while its integral remains finite.

## Statements

- [Integrating the logarithm around a circle](integrating-the-logarithm-around-a-circle.md) (`MeromorphicOn.circleIntegrable_log_norm`)

## In Mathlib

- [Integrating the positive part of the logarithm of the norm under the same hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrability/PosLog.lean#L62 "MeromorphicOn.circleIntegrable_posLog_norm") (`Mathlib/Analysis/SpecialFunctions/Integrability/PosLog`, `MeromorphicOn.circleIntegrable_posLog_norm`)
