# Sine network training and existential sine arithmetic are equivalent

Write $E_{\sin}$ for truth of existential sentences over $(\mathbb R,+,\times,<,=,0,1,\sin)$, with equality and strict inequality as atoms and conjunction and disjunction as connectives. Write $T_{\sin}$ for training with identity and sine activations. Its inputs are finite feedforward architectures with designated active weights and biases, finite rational data, an arithmetic cost expression, a comparison in $\{=,\le,<\}$, and a rational threshold. Parameters are real; inactive weights equal $1$ and inactive biases equal $0$.

**Theorem (sine case of the training completeness theorem).** The problems $E_{\sin}$ and $T_{\sin}$ are polynomial-time many-one equivalent. The reduction from $E_{\sin}$ can use all biases zero, binary input and target coordinates, and the comparison $=0$ with cost $c(a,b)=\sum_{j=1}^{m}(a_j-b_j)^2$ for predicted and target output vectors $a,b\in\mathbb R^m$, where $m$ is the number of outputs.

## Proof

For the training-to-sentence direction, quantify the active parameters and a value for each neuron on each datum. Constrain an input neuron's value to its given coordinate and every other value to the appropriate activation of the weighted sum plus bias. Introduce variables for intermediate cost calculations as well, so shared values need not be expanded into repeated terms. Rational constants can be encoded using integer numerals and multiplication by the denominator. The relation $r=u/v$ is encoded by $rv=u$ and $v\ne0$, where the latter is expressed as $v<0$ or $0<v$. The total cost comparison is expressible using $=$ and $<$. A topological ordering of the architecture ensures that these equations express the network evaluation, and the encoding has polynomial size.

For the reverse direction, first take a flat sine system. A constraint $x^2+1=0$ makes it infeasible and can be sent to a fixed no-instance; send the empty system to a fixed yes-instance. Such fixed instances can use one inactive unit-weight edge with identity activation and input $0$, with target $1$ or $0$, respectively. In the remaining cases give each variable $x$ a shared active weight $a_x$ on an edge from an input with coordinate $u_x$ to an identity relay. Each constraint $C$ has one output, which sums a separate branch for each variable occurrence $x_k$ of $C$. The ordinary branch value before activation is $a_{x_k}u_{x_k}+b_{C,k}p_{C,k}$, where $p_{C,k}$ is a private input coordinate and $b_{C,k}$ is a private active weight. Use sine only on the second branch of a constraint $x+\sin(y)=0$. For the second branch of an inversion constraint $C$ of the form $xy+1=0$, use instead

$$
t_C(a_yu_y+e_C)+b_{C,2}p_{C,2},
$$

where $t_C$ is an active weight and $e_C$ is a private input coordinate added at a relay belonging only to this branch. All unspecified edge weights are fixed at $1$. These formulas are realized by a feedforward network with one multiplication by an active weight per corresponding edge and identity relays for sums.

On the common datum set every $u_x=1$, every $e_C=0$, and set $p_{C,k}=1$ exactly for the inversion branches. Label unit-constraint outputs $1$ and all other outputs $0$. On each of two further data points for an inversion $C$ with variables $x,y$, set $(u_x,u_y,e_C)$ to $(1,0,1)$ and $(0,1,0)$, respectively. All other shared variable inputs and private $e$ inputs are zero. Turn on $p_{C',k}$ only at occurrences in other constraints $C'\ne C$ of the variable whose shared input is on. All labels are zero except the label of $C$ on its second datum, which is $1$.

Zero loss forces every output to equal its label. The common datum enforces unit, addition, and sine constraints. The two inversion data give $a_x+t_C=0$ and $t_Ca_y=1$, hence $a_xa_y+1=0$. Conversely, set the $a_x$ to a satisfying assignment, take $t_C=-a_x$ at each inversion, and choose $b_{C,k}=-a_{x_k}$ on ordinary branches and $b_{C,2}=-t_Ca_y$ on second inversion branches. These weights cancel both inversion branches on the common datum. On each inversion datum they cancel the branches of all other constraints, including sine branches because $\sin(0)=0$. The tested output has the required label by $a_x+t_C=0$ and $t_Ca_y=1$. There are linearly many neurons and data points in the size of the flat system, so writing the architecture and all coordinates takes polynomial time.

## Remarks

The inversion branch uses a local relay for the extra input $e_C$. This keeps that input from affecting other occurrences of $y$ when their outputs must be zero. The cancellation argument here uses $\sin(0)=0$ and is only for the sine specialization.

## Depends on

- [The neural network training problem](neural-network-training-problem.md)

## Proof depends on

- [Flat sine constraints capture existential sine arithmetic](flat-sine-constraints.md)

## Sources

- Teemu Hankala, Miika Hannula, Juha Kontinen and Jonni Virtema, “Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions,” AAAI 2024, <https://doi.org/10.1609/aaai.v38i11.29118>. Section IV, Definitions 17–18 (pp. 7–8), Lemma 20 (p. 9), and Theorem 23 and Figure 1 (pp. 10–13) in the [2023 arXiv version](https://arxiv.org/pdf/2305.11833v1); the reverse reduction above adapts the construction in Theorem 23.
