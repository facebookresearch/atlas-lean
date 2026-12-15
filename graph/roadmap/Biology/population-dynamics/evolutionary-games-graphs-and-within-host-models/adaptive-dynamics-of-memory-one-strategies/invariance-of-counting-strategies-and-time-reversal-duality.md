# Invariance of counting strategies and time-reversal duality under memory-one adaptive dynamics

**Setting.** In the repeated donation game with benefit $b$ and cost $c$, $b>c>0$ (payoffs $R=b-c$, $S=-c$, $T=b$, $P=0$, so $R+P=S+T$: equal gains from switching), a memory-one strategy is $p=(p_{CC},p_{CD},p_{DC},p_{DD})\in[0,1]^4$, the probability of cooperating after each outcome of the previous round (own move first). For $p,p'\in(0,1)^4$ the pair of strategies induces an ergodic Markov chain on $\{CC,CD,DC,DD\}$ with stationary law $v$, and the repeated-game payoff is $A(p,p')=Rv_{CC}+Sv_{CD}+Tv_{DC}+Pv_{DD}$. *Adaptive dynamics* moves a homogeneous population up the selection gradient,

$$\dot p_{ij}=\frac{\partial A(p,p')}{\partial p_{ij}}\Big|_{p'=p},\qquad i,j\in\{C,D\}.$$

**Theorem.**

(1) *Counting strategies are invariant.* The three-dimensional set $\mathcal C=\{p\in[0,1]^4:p_{CD}=p_{DC}\}$ of strategies that respond only to the number of cooperators in the previous round is invariant: if $p(0)\in\mathcal C$ then $p(t)\in\mathcal C$ for all $t$. Moreover $d=p_{CD}-p_{DC}$ satisfies

$$\dot d=\Phi(p)\,(b-c)\,(1-p_{CD}+p_{DC})\,d\,(p_{CC}-p_{CD}-p_{DC}+p_{DD})$$

for a factor $\Phi(p)$ that is negative in the interior $(0,1)^4$, namely $-p_{DD}(1-p_{DD}+p_{CC})(1-p_{CC})$ divided by the positive common denominator of the dynamics, so, off $\mathcal C$, $|d|$ decreases exactly where $p_{CC}+p_{DD}>p_{CD}+p_{DC}$; $\mathcal C$ is invariant but not a local attractor. The invariance holds for every symmetric repeated $2\times2$ game; for memory-$n$ strategies and any fixed sequence $s=(s_1,\dots,s_{n-1})$ of moves, the condition $p_{CsDs}=p_{DsCs}$ is invariant in every repeated $2\times2$ game (Proposition 7), where $p_{CsDs}$ is the probability of cooperating when, in the oldest of the $n$ remembered rounds, the player cooperated and the co-player defected, and in each of the later $n-1$ rounds both players made the move $s_i$, and $p_{DsCs}$ is the same with the oldest round reversed.

(2) *Time-reversal duality.* If $p(t)$ solves the dynamics on $(a',b')$, then

$$\tilde p(t)=\big(1-p_{DD},\,1-p_{DC},\,1-p_{CD},\,1-p_{CC}\big)(-t)$$

solves it on $(-b',-a')$. The involution $p\mapsto\tilde p$ is the reflection of $[0,1]^4$ through the plane $\{p_{CC}+p_{DD}=1,\ p_{CD}+p_{DC}=1\}$; it maps critical points to critical points and exchanges forward and backward limit sets. This duality uses equal gains from switching.

## Remarks

LaPorte, Hilbe and Nowak (Methods, the paragraph after the proof of Proposition 1) say that, from their Eq. (21), "the distance $d$ to the set of counting strategies decreases at a given time if and only if $\mathbf p\in(0,1)^4$ satisfies $p_{CC}+p_{DD}>p_{CD}+p_{DC}$". This fails on the counting set $\mathcal C$, see the Expansion; the statement keeps it off $\mathcal C$.

The source introduces its notation for memory-$n$ strategies by an example (Methods, before Proposition 7): "the component $p_{CDCDDC}$ of a memory-3 strategy of player 1 denotes the probability of cooperation if the outcomes of the most recent three rounds were $CD$, $DD$, $CC$, in that order". Its Eq. (42), where a step of the chain sends the history $(Cs;Ds)$ to $(sC;sC)$ and $(sC;sD)$, dropping the first round and appending the new one, makes the first round the oldest.

## Expansion

Using the determinant representation of the payoff, the adaptive dynamics multiplied by a positive common denominator has the form $\dot p_{ij}\propto f_{ij}\,(b\,g_{ij}+c\,h_{ij})$ with explicit polynomials. One checks $f_{CD}=f_{DC}$ on the relevant arguments, while $g_{CD}-g_{DC}$ and $h_{CD}-h_{DC}$ both factor through $(p_{CD}-p_{DC})(p_{CC}-p_{CD}-p_{DC}+p_{DD})$, giving the equation for $\dot d$ and hence invariance. Conceptually, at a counting strategy the stationary law is unchanged to first order by moving off $\mathcal C$, so no infinitesimal mutant gains by distinguishing $CD$ from $DC$. For the duality, the source gives an intuitive argument through a sequence of payoff-matrix transformations (relabelling cooperation and defection) that is available only when $R+P=S+T$; formally, componentwise one verifies $\dot{\tilde p}_{CC}(-t)=\dot p_{CC}(t)$ from the polynomial forms.

The following is derived here, not stated in the source. The source's sentence on the decrease of $d$ fails on $\mathcal C$: the counting strategy $p=(0.9,0.3,0.3,0.5)$ lies in $(0,1)^4$ and has $p_{CC}+p_{DD}=1.4>0.6=p_{CD}+p_{DC}$, but the solution through it stays in $\mathcal C$, so $d$ stays $0$ and $|d|$ does not decrease. Off $\mathcal C$, $d\ne0$ and $|d|$ has derivative $\operatorname{sign}(d)\,\dot d=\Phi(p)\,(b-c)\,(1-p_{CD}+p_{DC})\,|d|\,(p_{CC}+p_{DD}-p_{CD}-p_{DC})$, which is negative exactly where $p_{CC}+p_{DD}>p_{CD}+p_{DC}$, as $\Phi(p)<0$ and $1-p_{CD}+p_{DC}>0$ in $(0,1)^4$.

## Depends on

- [Fitness gradient](../../adaptive-dynamics-and-selection-mutation-models/classification-of-adaptive-dynamics-singular-str/fitness-gradient.md)
- [Markov matrix](../../replicator-dynamics-and-evolutionary-stability/zero-determinant-strategies-in-iterated-games/markov-matrix.md)

## Sources

- LaPorte P, Hilbe C, Nowak MA. Adaptive dynamics of memory-one strategies in the repeated donation game. *PLoS Computational Biology* 19 (2023). <https://doi.org/10.1371/journal.pcbi.1010987> (PMCID: PMC10337984). Eq. (6); Propositions 1, 2, 6 and 7, Eqs. (17), (18), (21) and (42), the paragraph after the proof of Proposition 1 and the notation before Proposition 7 in Methods.
