# Typing in atomic System F

Atomic System F, written $\mathrm F_{\mathrm{at}}$, restricts the **witness** in a type application, not the type being quantified. Use [System F in Church style](../../normalization-and-logical-relations/system-f-in-church-style.md), with $\forall$ for its type binder. The judgement $\Gamma\vdash_{\mathrm{at}}t:A$ uses the [typing rules of System F](../the-five-typing-rules-of-pure-system-f/typing.md) with just one change: the only rule for type application is

$$
\frac{\Gamma\vdash_{\mathrm{at}}t:\forall X.\,B}
     {\Gamma\vdash_{\mathrm{at}}t[Y]:B[Y/X]}
\qquad (Y\text{ a type variable}).
$$

Here $\Gamma$ assigns types to finitely many term variables, $t[Y]$ applies $t$ to the type argument $Y$, and $B[Y/X]$ is capture-avoiding instantiation. In particular the body $B$ can itself contain quantifiers.

## Depends on

- [System F in Church style](../../normalization-and-logical-relations/system-f-in-church-style.md)
- [Scoped types of pure System F](../scoped-pure-system-f/ty.md)
- [Scoped terms of pure System F](../scoped-pure-system-f/tm.md)
- [Term variable contexts of System F](../scoped-pure-system-f/ctx.md)
- [Instantiating the newest type binder of a type](../scoped-pure-system-f/instantiate.md)
- [Extrinsic typing of pure System F terms](../the-five-typing-rules-of-pure-system-f/typing.md)

## Proof depends on

None. This is a definition.

## Sources

- Paolo Pistone and Luca Tranchini, [What's Decidable About (Atomic) Polymorphism?](https://drops.dagstuhl.de/storage/00lipics/lipics-vol195-fscd2021/LIPIcs.FSCD.2021.27/LIPIcs.FSCD.2021.27.pdf), FSCD 2021, LIPIcs 195, §2, pp. 27:4–27:5 (Church-style terms, witnesses and the atomic restriction).
