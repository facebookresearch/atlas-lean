# Peleg's axiomatization of the core via consistency

Peleg characterized the core on balanced TU games by nonemptiness, individual rationality, superadditivity of the solution, and consistency with respect to the Davis-Maschler reduced game together with its converse.

**Setting.** Let $U$ be an infinite set of potential players and $\Gamma_B$ the class of balanced TU games $(N,v)$, $N\subseteq U$ finite nonempty. A solution $\sigma$ on $\Gamma_B$ assigns $\sigma(N,v)\subseteq\{x\in\mathbb{R}^N:x(N)\le v(N)\}$. The core is $C(N,v)=\{x\in\mathbb{R}^N:x(N)=v(N),\ x(S)\ge v(S)\ \forall S\subseteq N\}$. Reduced games $(S,v_{S,x})$ are those of Davis and Maschler: $v_{S,x}(S)=v(N)-x(N\setminus S)$, $v_{S,x}(\emptyset)=0$, and $v_{S,x}(T)=\max_{Q\subseteq N\setminus S}(v(T\cup Q)-x(Q))$ otherwise. The properties are:

- NE: $\sigma(N,v)\ne\emptyset$.
- IR: $x\in\sigma(N,v)$ implies $x_i\ge v(\{i\})$ for all $i$.
- SUPA: $\sigma(N,v)+\sigma(N,w)\subseteq\sigma(N,v+w)$ for games in $\Gamma_B$.
- RGP: if $x\in\sigma(N,v)$ and $\emptyset\ne S\subseteq N$, then $(S,v_{S,x})\in\Gamma_B$ and $x_S\in\sigma(S,v_{S,x})$.
- CRGP: if $|N|\ge 2$, $x(N)=v(N)$, and for every two-player $S\subseteq N$ one has $(S,v_{S,x})\in\Gamma_B$ and $x_S\in\sigma(S,v_{S,x})$, then $x\in\sigma(N,v)$.

**Theorem (Peleg 1986).** The core is the unique solution on $\Gamma_B$ satisfying NE, IR, SUPA, RGP and CRGP.

## Depends on

None.

## Proof depends on

- [Bondareva-Shapley theorem](../../bondareva-shapley-theorem/bondareva-shapley.md)

## Expansion

- By the Bondareva-Shapley theorem balanced games have nonempty cores, so the core satisfies NE; IR and SUPA are immediate, and reduced games at core points are balanced with $x_S$ in their cores.
- Inclusion in the core: IR in the one-player reduced game gives efficiency, and IR in the two-player reduced game on $\{i,j\}$ with $i\in T$, $j\notin T$ gives $x(T)\ge v(T)$.
- Reverse inclusion by induction on $|N|$, using CRGP for $|N|\ge 3$ and an extension of small games to larger ones in the infinite universe for $|N|\le 2$.

## Sources

- Peleg, B. (1986). On the reduced game property and its converse. International Journal of Game Theory 15, 187-200. [doi:10.1007/bf01769258](https://doi.org/10.1007/bf01769258)
