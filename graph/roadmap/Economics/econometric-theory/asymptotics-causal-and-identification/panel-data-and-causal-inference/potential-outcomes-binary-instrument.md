# Potential outcomes with a binary instrument and compliance types

This framework describes an instrumental-variables study through potential treatments and potential outcomes, classifies units by how their treatment responds to a binary instrument, and states the exclusion, independence and monotonicity conditions behind local average treatment effects.

**Setting.** A binary instrument $Z\in\{0,1\}$ with $0<\Pr(Z=1)<1$, potential treatments $D(0),D(1)\in\{0,1\}$ and potential outcomes $Y(d,z)$ for $d,z\in\{0,1\}$, under no interference between units. Observed are $D=ZD(1)+(1-Z)D(0)$ and $Y=Y(D,Z)$.

**Definition (Valid binary instrument).** The instrument satisfies

- exclusion: $Y(d,0)=Y(d,1)=:Y(d)$ almost surely for $d=0,1$;
- independence: $(Y(0),Y(1),D(0),D(1))$ is independent of $Z$;
- relevance: $\mathbb{E}[D\mid Z=1]\neq\mathbb{E}[D\mid Z=0]$;
- monotonicity: $D(1)\ge D(0)$ almost surely.

**Definition (Compliance types).** A unit is a complier if $D(1)=1,D(0)=0$, an always-taker if $D(0)=D(1)=1$, a never-taker if $D(0)=D(1)=0$, and a defier if $D(1)=0,D(0)=1$. Monotonicity rules out defiers. If $Y(1)-Y(0)$ is integrable on the event $D(1)>D(0)$, which has positive probability by relevance and monotonicity, the complier average causal effect is

$$
\tau_c=\mathbb{E}[Y(1)-Y(0)\mid D(1)>D(0)].
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- [J. D. Angrist, G. W. Imbens and D. B. Rubin, Identification of Causal Effects Using Instrumental Variables, Journal of the American Statistical Association 91 (1996), 444-455](https://doi.org/10.1080/01621459.1996.10476902)
