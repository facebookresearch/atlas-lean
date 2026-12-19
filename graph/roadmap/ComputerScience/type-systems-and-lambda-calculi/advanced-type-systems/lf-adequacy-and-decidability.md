# Harper–Honsell–Plotkin: the LF logical framework

LF is the dependently typed lambda calculus λΠ used as a meta-language for logics. Its definitional equality is β-conversion at all three levels, and all of its judgements are decidable. Adequacy of an encoding is proved one signature at a time; the source proves it for first-order arithmetic.

**Theorem (Harper, Honsell and Plotkin, 1993).** LF has three levels of terms: kinds $K ::= \mathrm{Type} \mid \Pi x{:}A.\, K$, families $A ::= a \mid \Pi x{:}A.\, B \mid \lambda x{:}A.\, B \mid A\, M$, and objects $M ::= c \mid x \mid \lambda x{:}A.\, M \mid M\, N$. Family constants $a$ and object constants $c$ are declared in a signature $\Sigma$, and the judgements are $\vdash \Sigma\ \mathrm{sig}$, $\vdash_\Sigma \Gamma$, $\Gamma \vdash_\Sigma K$, $\Gamma \vdash_\Sigma A : K$, $\Gamma \vdash_\Sigma M : A$, and definitional equality of kinds, families and objects. Definitional equality $\equiv$ is $\beta$-conversion of entities of all three levels: the symmetric and transitive closure of parallel nested reduction, with $\beta$-rules for object and family redexes and compatibility through every kind, family and object former. It enters typing through the conversion rules for families ($\Gamma \vdash_\Sigma A : K$, $\Gamma \vdash_\Sigma K'$ and $K \equiv K'$ give $A : K'$) and for objects. So, for $a : \mathrm{Type}$ and $c : a$, the kinds $\Pi x{:}a.\, \mathrm{Type}$ and $\Pi x{:}(\lambda y{:}a.\, a)\, c.\, \mathrm{Type}$ are definitionally equal.

(i) (Church–Rosser and normalization.) Parallel reduction has the diamond property on all terms, well-typed or not, so $\to^*$ is Church–Rosser. Every valid kind, family and object is strongly normalizing.

(ii) (Decidability.) All assertions of the LF type system are recursively decidable: validity of signatures and contexts, kinding, typing, and definitional equality of valid terms at all three levels.

(iii) (Adequacy for first-order arithmetic.) Let $\Sigma_{\mathrm{FOL}}$ be the source's signature, with the following declarations:

- types $\iota, o : \mathrm{Type}$;
- term constructors $0 : \iota$, $\mathrm{succ} : \iota \to \iota$, and $+, \times : \iota \to \iota \to \iota$;
- formula constructors $=, < : \iota \to \iota \to o$, $\neg : o \to o$, $\wedge, \vee, \supset : o \to o \to o$, and $\forall, \exists : (\iota \to o) \to o$;
- $\mathrm{true} : o \to \mathrm{Type}$;
- one constant for each of the source's natural deduction rules $\mathrm{raa}$, $\mathrm{imp\text{-}i}$, $\mathrm{all\text{-}i}$, $\mathrm{all\text{-}e}$ and $\mathrm{some\text{-}e}$, for example $\mathrm{imp\text{-}i} : \Pi p{:}o.\, \Pi q{:}o.\, (\mathrm{true}\, p \to \mathrm{true}\, q) \to \mathrm{true}(\supset p\, q)$ and $\mathrm{all\text{-}e} : \Pi F{:}\iota \to o.\, \Pi x{:}\iota.\, \mathrm{true}(\forall(\lambda x{:}\iota.\, F x)) \to \mathrm{true}(F x)$.

For a finite set $X$ of variables, let $\Gamma_X = x_1{:}\iota, \dots, x_n{:}\iota$. The encoding $\varepsilon_X$ is a bijection between the terms, respectively the formulas, of first-order arithmetic with free variables in $X$ and the canonical forms of type $\iota$, respectively $o$, in $\Sigma_{\mathrm{FOL}}$ and $\Gamma_X$. For a proof context $(X, \Delta)$ with $\Delta = \xi_1{:}\varphi_1, \dots, \xi_n{:}\varphi_n$, the encoding $\varepsilon_{X,\Delta}$ is a bijection between the valid proof expressions of $\varphi$ with respect to $(X, \Delta)$, built from those five rules and hypotheses, and the canonical terms of type $\mathrm{true}(\varepsilon_X(\varphi))$ in $\Sigma_{\mathrm{FOL}}$ and $\Gamma_{X,\Delta} = \Gamma_X, \xi_1{:}\mathrm{true}(\varepsilon_X(\varphi_1)), \dots, \xi_n{:}\mathrm{true}(\varepsilon_X(\varphi_n))$. All these encodings are compositional: the encoding of a substitution instance is the capture-avoiding substitution of the encodings, $\varepsilon_{X',\Delta'}(\Pi[\vec t, \vec \Pi]) = [\varepsilon(\vec t), \varepsilon(\vec\Pi) / \vec x, \vec \xi]\, \varepsilon_{X,\Delta}(\Pi)$. Literal substitution is enough here: every variable substituted for has an atomic type ($\iota$ or $\mathrm{true}(\cdot)$, arity 0), so substituting canonical terms creates no $\beta$-redex and the result is again canonical.

Adequacy is a property of the signature, not of LF. Adding a constant $c : \mathrm{true}\, \ulcorner \varphi_0 \urcorner$, for a closed formula $\varphi_0$ with no proof, produces a canonical object that represents no proof expression.

## Expansion

For (i), the diamond property for parallel reduction is proved by the Tait–Martin-Löf method. It holds for all terms because $\eta$ is excluded; with $\eta$, Church–Rosser fails for ill-typed terms. Strong normalization is proved by a translation into simple types that erases dependency and preserves reduction steps. For (ii), Church–Rosser and strong normalization decide definitional equality of valid terms: reduce both to normal form and compare up to $\alpha$. Typing is then decided by the source's algorithmic presentation of the system, which uses the derived rules (weakening, strengthening, transitivity) and unicity of types and kinds.

For (iii), the encoding of syntax is inverted by a decoding $\delta_X$, defined by recursion on canonical forms. It is total because, by the characterization of canonical forms, a canonical object of atomic type is a fully applied constant or variable, and inspection of $\Sigma_{\mathrm{FOL}}$ lists every possible head. Proofs are treated the same way with $\delta_{X,\Delta}$. Compositionality is an induction on terms, formulas and proof expressions.

Key unstated prerequisites needed before this node is ready for formalization:

- The LF syntax, the Table 1–2 typing rules and the Table 3 parallel reduction, at all three levels.
- The diamond property, Church–Rosser, and strong normalization through the erasure into simple types.
- The source's algorithmic typing system and its equivalence with the declarative one.
- Normal and canonical forms of LF (arity, full application), with their characterization lemmas.
- First-order arithmetic, the proof-expression calculus with its validity rules, and the encodings $\varepsilon$ and decodings $\delta$.

## Depends on

- [The calculus λP](the-lambda-p-calculus/the-calculus-lambda-p.md)

## Proof depends on

- [The calculus λP](the-lambda-p-calculus/the-calculus-lambda-p.md)
- [Translating λP into simple types](the-lambda-p-calculus/translating-lambda-p-into-simple-types.md)
- [Strong normalization of λP](the-lambda-p-calculus/strong-normalization-of-lambda-p.md)

## Sources

- R. Harper, F. Honsell and G. Plotkin, "A framework for defining logics", *Journal of the ACM* 40(1) (1993), 143–184, [https://doi.org/10.1145/138027.138060](https://doi.org/10.1145/138027.138060) (§2.1 and Tables 1–3: syntax, typing and parallel reduction; §2.2: definitional equality as $\beta$-conversion at all three levels, Proposition 2.1 and Corollary 2.2; Theorem 2.5, strong normalization; Theorem 2.6, decidability; §2.4, canonical forms; §3.1, Theorems 3.1 and 3.2, adequacy for terms and formulas; §4.1, Table 4 and Theorem 4.1, adequacy for proofs).
