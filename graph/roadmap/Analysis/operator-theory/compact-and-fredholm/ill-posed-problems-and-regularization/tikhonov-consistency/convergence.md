# Convergence of Tikhonov regularization with parameter equal to noise level

Let $A : H \to K$ be a bounded linear operator between real Hilbert spaces, let $x^\dagger \in (\ker A)^\perp$ and $b = A x^\dagger$. Suppose that for all sufficiently small $\delta > 0$, $x_\delta$ solves $(A^*A + \delta I)x_\delta = A^* b_\delta$ with $\|b_\delta - b\| \le \delta$. Then $x_\delta \to x^\dagger$ as $\delta \to 0^+$.

The classical setting, with the source condition $x^\dagger = A^* w$ for some $w \in K$ and the data hypothesis for every $\delta > 0$, is a special case, since the range of $A^*$ is orthogonal to $\ker A$. The source condition is needed only for the rate $O(\sqrt{\delta})$ of the consistency bound, not for convergence: every element of $(\ker A)^\perp$ is a limit of elements $A^* w'$, to which that bound applies.
