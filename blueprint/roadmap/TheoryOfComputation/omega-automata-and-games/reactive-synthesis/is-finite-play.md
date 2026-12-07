# Finite play compliant with a strategy

Let $f$ be a strategy of the system with initial
memory value $m_0$ in a game structure, and let $k$ be a natural number. A finite sequence of
states $s_0, \dots, s_k$ is a finite $f$-compliant play from a state $s$ if $s_0 = s$, there are
memory values $m_0, \dots, m_k$, starting with the initial one, such that for every $l < k$ the
input of $s_{l+1}$ is allowed at $s_l$ and $f(m_l, s_l, x_{l+1}) = (m_{l+1}, y_{l+1})$, where
$s_{l+1} = (x_{l+1}, y_{l+1})$, and the play cannot go on at $s_k$: either no input is allowed at
$s_k$, or the environment chooses an input allowed at $s_k$ that $f$ does not answer at
$(m_k, s_k)$, whether or not some output is allowed at $s_k$ after that input. Here $s$ may be any
state, initial or not: the initial constraints play no role.

In the source, a play is a maximal sequence of states that starts at an initial state, one
satisfying $\theta_e$ and $\theta_s$, and in which each state is a successor of the one before,
where $(x', y')$ is a successor of $s$ when $x'$ is allowed at $s$ and $y'$ is allowed at $s$
after $x'$; its winning region $W_s$ is defined through the plays from each state $s$.

## Sources

- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors' preprint of 25 May 2011 (the version read): Section 2.3.
