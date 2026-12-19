# Morrisett–Walker–Crary–Glew: from System F to typed assembly language

Types can be kept all the way down to machine code. Typed assembly language (TAL) has a sound type system for registers, heap and code blocks, and a compiler built from typed translations maps every well-typed polymorphic source program to a well-formed TAL program.

**Theorem (Morrisett, Walker, Crary and Glew, 1999).** Let $\lambda F$ be the source language of the paper: a call-by-value polymorphic lambda calculus with integers, arithmetic, a conditional on zero, tuples, recursive function definitions and type abstraction. Let TAL be the paper's typed assembly language: an abstract machine state $P = (H, R, I)$ consists of a heap $H$ of labelled code blocks and tuples, a register file $R$ and an instruction sequence $I$; types include type variables, integers, polymorphic code types $\forall[\vec\alpha].\, \Gamma$ (with $\Gamma$ a register file type), tuple types and existential types; and the judgement $\vdash P$ says that $P$ is well formed. Call $P$ halted if its current instruction is $\mathrm{halt}[\tau]$ and register $r_1$ holds a value of type $\tau$.

(i) (Type soundness of TAL.) If $\vdash P$ and $P \longmapsto^* P'$, then $\vdash P'$, and $P'$ is either halted or has a successor $P' \longmapsto P''$. Thus a well-formed TAL program never reaches a stuck state: it runs forever or halts with a value of the declared type in $r_1$.

(ii) (Type preservation of the compiler.) The compiler is the composite of CPS conversion $\lambda F \to \lambda K$, closure conversion $\lambda K \to \lambda C$ (closures as existential packages), hoisting $\lambda C \to \lambda H$, explicit allocation $\lambda H \to \lambda A$ and code generation $\lambda A \to \mathrm{TAL}$. Each stage maps types to types, and maps every closed well-typed program of the preceding language to a closed well-typed program of the next, at the translated type. Hence for every closed $\lambda F$ term $e$ with $\vdash e : \mathrm{int}$, the compiled program $P$ satisfies $\vdash P$, and by (i) it never gets stuck.

Neither part says that $P$ computes the same result as $e$. A compiler that ignored its input and emitted a fixed well-formed program would also be type preserving; operational correctness of this compiler is a separate theorem and is not claimed.

## Expansion

Part (i) is proved in the usual progress-and-preservation style for the abstract machine. Well-formedness of the heap, register file and instruction sequence is checked against a heap type and the register file type of the current code block. Each instruction form gets a lemma: well-formed states step to well-formed states, and every well-formed state that is not halted can step. Polymorphic code blocks and existential packages need substitution lemmas for types.

Part (ii) is proved stage by stage. For each translation one states the type translation and proves by induction on typing derivations that translated terms have the translated types. The closure-conversion case uses existential types to hide the environment type. The code-generation case maps the typed intermediate language $\lambda A$ to TAL blocks with register file types.

Key unstated prerequisites needed before this node is ready for formalization:

- The five typed languages $\lambda F$, $\lambda K$, $\lambda C$, $\lambda H$, $\lambda A$, with their type systems.
- The TAL abstract machine, its operational semantics and its well-formedness judgement for heaps, register files and instruction sequences.
- Progress and preservation lemmas for TAL instructions, with type substitution lemmas.
- The typing lemma for each translation stage.

## Depends on

- [Syntactic type soundness](../type-soundness/syntactic-type-soundness.md)

## Proof depends on

- [Syntactic type soundness](../type-soundness/syntactic-type-soundness.md)
- [Progress and preservation make the anchor safe](../type-soundness/safe-of-progress-preservation.md)

## Sources

- G. Morrisett, D. Walker, K. Crary and N. Glew, "From System F to typed assembly language", *ACM Transactions on Programming Languages and Systems* 21(3) (1999), 527–568, [https://doi.org/10.1145/319301.319345](https://doi.org/10.1145/319301.319345) (the TAL type soundness theorem, and the type-correctness lemmas for CPS conversion, closure conversion, hoisting, allocation and code generation).
