# Is Branching SDE

A measurable, independently driven binary branching SDE realization with founder law $\mu_0$,
potential $\Psi$, division rate $b$, death rate $d$ and noise coefficient $\sqrt{\tau}$. Under $P$,
the initial state has law $\mu_0$, each coordinate of each cell's driving path is a real Brownian
motion, the clocks are unit exponential and the marks uniform on $[0, 1]$, all jointly independent
(`driverFamily`), and the genealogy's fields are measurable. Almost surely: the root cell `[]` is
born at time 0 at the initial state; each born cell's path is continuous and solves the
additive-noise gradient SDE
$X(u) = X(0) - \int_0^u \nabla \Psi(\mathrm{birth} + r)(X(r))\,dr + \sqrt{\tau}\,(B(u) - B(0))$ in
time since birth; its lifetime is the time at which its integrated rate `hazard b d` reaches its
clock (infinite if it never does); at a finite event it divides if its mark $m$ satisfies
$m(b+d) < b$ at the event time and position, which, when $b, d \ge 0$ and $b + d > 0$ there, chooses
division with probability $b/(b+d)$, and otherwise dies; both daughters of a dividing cell are born
at its event time at its event position, and the daughters of other cells are never born (infinite
birth time).
