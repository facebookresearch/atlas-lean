# Yao's simulated tables decode to the prescribed output

Fix a positive integer $\kappa$ and a finite Boolean circuit with ordered circuit inputs and outputs. Number its two-input gates $1,\ldots,m$ in topological order: each gate takes an ordered pair of wires from the circuit inputs and earlier gate outputs, and produces a distinct new wire. The circuit outputs are designated gate-output wires. For each wire $w$, choose an active label $L_w=(k_w,p_w)$ with $k_w\in\{0,1\}^{\kappa}$ and $p_w\in\{0,1\}$, encoded by the key followed by the pointer bit. Let $H$ be any function from finite bit strings to $\{0,1\}^{\kappa+1}$, and let $h$ be its last output bit. Notation such as $H(k_a,k_b,i)$ and $h(k_w,\mathrm{out},j)$ uses injective tuple encodings with disjoint ranges for gate and output queries; $\mathrm{out}$ is a fixed output tag. Write $\oplus$ for bitwise exclusive or.

For gate $i$ with input wires $a,b$ and output wire $c$, put $H(k_a,k_b,i)\oplus L_c$ in slot $(p_a,p_b)$ of its table, indexed by pairs of bits. Fill the other three slots with arbitrary $(\kappa+1)$-bit strings. For each circuit-output wire $w$ driven by gate $j$, prescribe a bit $z_w$. Put $h(k_w,\mathrm{out},j)\oplus z_w$ in slot $p_w$ of its two-entry decoding table, and fill the other slot with an arbitrary bit.

Starting with the chosen labels on the circuit input wires, evaluate the gates in order. At each gate, select the entry indexed by the two current pointer bits and XOR it with $H$ evaluated on the two current keys and that gate's index. Decode each circuit output by selecting the entry indexed by its resulting pointer and XORing it with $h$ evaluated on its resulting key, the output tag, and the driving gate's index. For every choice of labels, $H$, and inactive entries, this procedure recovers the chosen label on every gate-output wire and returns the prescribed bits in circuit-output order.

## Depends on

- [Garbling schemes and Yao's construction](garbled-circuits-and-the-correctness-of-yao-s.md)

## Proof depends on

None.

## Sources

- D. Evans, V. Kolesnikov and M. Rosulek, A Pragmatic Introduction to Secure Multi-Party Computation, Foundations and Trends in Privacy and Security 2(2–3), 2018, June 11, 2022 version, https://securecomputation.org/docs/pragmaticmpc.pdf, Section 3.1.1, pp. 36–37, and Section 3.1.2, Figures 3.1–3.2, pp. 38–39.
