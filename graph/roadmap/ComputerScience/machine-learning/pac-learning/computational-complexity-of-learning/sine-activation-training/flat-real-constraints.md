# Feasibility of flat real constraints

Fix a set $\tau$ of unary functions $\mathbb R\to\mathbb R$. An input to $\mathrm{ETR}_\tau$-INV-FLAT is a finite set of constraints. Each constraint has one of four forms:

$$
x=1,\qquad x+y+z=0,\qquad xy+1=0,\qquad x+f(y)=0\quad(f\in\tau).
$$

Here $x,y,z$ are variable symbols, and positions in a constraint may use the same variable. The decision problem asks whether **one** assignment of real numbers to the variables satisfies all constraints. The four forms are called unit, addition, inversion and function constraints, respectively.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Hankala, M. Hannula, J. Kontinen and J. Virtema, [Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions](https://ojs.aaai.org/index.php/AAAI/article/download/29118/30114), AAAI 2024, p. 12282, Definition 16 and (5); see also the repeated-variable inversion constraint in the proof of Theorem 18.
