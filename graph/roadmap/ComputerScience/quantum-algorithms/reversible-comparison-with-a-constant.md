# Reversible comparison with a constant

Fix the gate set NOT, CNOT and Toffoli and call an ancilla clean if it starts and ends in $0$. For every $w \ge 1$ and every integer $c$ with $0 \le c \le 2^w$ there is a circuit over this gate set with $O(w)$ gates and $O(w)$ clean ancillas that maps $\lvert r \rangle \lvert t \rangle$ to $\lvert r \rangle \lvert t \oplus [r < c] \rangle$ for every $w$-bit $r$ and every bit $t$, where $[r < c]$ is $1$ if $r < c$ and $0$ otherwise. For $c = 0$ it acts as the identity, and for $c = 2^w$ as an unconditional $X$ on the target.

## Proof

For $c = 0$ there is nothing to do, and for $c = 2^w$ every $w$-bit $r$ satisfies $r < c$, so the target is flipped by a NOT gate. For $0 < c < 2^w$, load $c$ by NOT gates into a fresh $w$-bit register $a$ and append a fresh zero qubit to the register holding $r$ to form an $(n+1)$-bit register $b$ with $n = w$ and top bit $0$. By [the plain adder run as a subtractor](reversible-plain-adder-and-subtractor-with-linearly-many-gates.md), running the adder in reverse on $\lvert a, b \rangle = \lvert c, r \rangle$ leaves $a$ unchanged and puts into the top qubit of $b$ the bit $[r < c]$. A CNOT gate copies this bit into the target $t$. Running the adder forward again restores $b = r$ with its top qubit $0$, and the NOT gates unload $c$. All the ancillas, the loaded register, the top qubit and the carry register are back in $0$, and the number of gates and ancillas is $O(w)$.

## Depends on

None.

## Proof depends on

- [Reversible plain adder and subtractor with linearly many gates](reversible-plain-adder-and-subtractor-with-linearly-many-gates.md)

## Sources

- V. Vedral, A. Barenco and A. Ekert, "Quantum networks for elementary arithmetic operations", *Physical Review A* 54 (1996), 147–153, arXiv:quant-ph/9511018, <https://arxiv.org/abs/quant-ph/9511018>: Section III.A (the overflow bit of the subtractor as a comparison of two numbers) and Section III.B (its use in the modular adder). The page applies that comparison with the constant $c$ in the first register.
