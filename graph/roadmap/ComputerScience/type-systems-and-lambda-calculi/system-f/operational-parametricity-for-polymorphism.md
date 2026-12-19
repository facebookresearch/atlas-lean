# Pitts: operationally based parametricity for polymorphic types

In PolyPCF, a polymorphic PCF with lists and recursion, contextual equivalence observes evaluation to nil at list type. It coincides with a logical relation built from the operational semantics, whose type parameters range over ⊤⊤-closed relations. One consequence: every closed term of type ∀α.α→α is equivalent to the identity or to bottom.

**Theorem (Pitts, 2000).** PolyPCF has types $\tau ::= \alpha \mid \tau \to \tau \mid \forall \alpha.\, \tau \mid \tau\ \mathrm{list}$ and explicitly typed terms built from variables, $\lambda x{:}\tau.\, M$, application $F A$, type abstraction $\Lambda \alpha.\, M$, type application $G\, \tau$, $\mathrm{fix}(F)$, $\mathrm{nil}_\tau$, $H :: T$, and $\mathrm{case}\ L\ \mathrm{of}\ \{\mathrm{nil} \Rightarrow M_1 \mid h :: t \Rightarrow M_2\}$. Closed terms evaluate, $M \Downarrow V$, to values $V ::= \lambda x{:}\tau.\, M \mid \Lambda \alpha.\, M \mid \mathrm{nil}_\tau \mid M :: M$. Evaluation is call-by-name and does not evaluate under $\Lambda$. Two terms are contextually equivalent, $\Gamma \vdash M_1 =_{\mathrm{ctx}} M_2 : \tau$, if for every context $\mathcal{M}[-]$ with $\mathcal{M}[M_1], \mathcal{M}[M_2]$ closed of some list type $\tau'\ \mathrm{list}$, $\mathcal{M}[M_1] \Downarrow \mathrm{nil}_{\tau'}$ if and only if $\mathcal{M}[M_2] \Downarrow \mathrm{nil}_{\tau'}$. This coincides with observational congruence $=_{\mathrm{obs}}$, the largest adequate, compatible and substitutive relation. Here adequate means that related closed list-type terms either both evaluate to $\mathrm{nil}$ or both do not.

Frame stacks are $S ::= \mathrm{Id} \mid S \circ (-\, M) \mid S \circ (-\, \tau) \mid S \circ (\mathrm{case}\ -\ \mathrm{of}\ \{\cdots\})$. For a stack $S$ from $\tau$ to a list type and a closed $M : \tau$, write $S \top M$ for $S\, M \Downarrow \mathrm{nil}$. For a relation $r$ between closed terms of closed types $\tau, \tau'$, the stack relation $r^\top$ consists of the pairs $(S, S')$ of such list-result stacks with $S \top M \Leftrightarrow S' \top M'$ for all $(M, M') \in r$. Dually, $s^\top$ consists of the pairs of terms $(M, M')$ with $S \top M \Leftrightarrow S' \top M'$ for all $(S, S') \in s$. A relation is ⊤⊤-closed if $r = r^{\top\top}$. The actions of the type formers are:

- $(F, F') \in r_1 \to r_2$ iff $(F A, F' A') \in r_2$ for all $(A, A') \in r_1$;
- $(G, G') \in \forall r.\, R(r)$ iff $(G\, \tau_2, G'\, \tau_2') \in R(r)$ for all closed $\tau_2, \tau_2'$ and all $r \in \mathrm{Rel}(\tau_2, \tau_2')$;
- $(r_1)\mathrm{list}$ is the greatest fixed point of $r_2 \mapsto (\{(\mathrm{nil}, \mathrm{nil})\} \cup \{(H :: T, H' :: T') : (H, H') \in r_1, (T, T') \in r_2\})^{\top\top}$.

The logical relation is defined by $\Delta_{\alpha_i}(\vec r / \vec\alpha) = r_i$, $\Delta_{\tau \to \tau'} = \Delta_\tau \to \Delta_{\tau'}$, $\Delta_{\forall \alpha.\, \tau}(\vec r / \vec \alpha) = \forall r.\, \Delta_\tau(r^{\top\top}/\alpha, \vec r / \vec\alpha)$ and $\Delta_{\tau\ \mathrm{list}} = (\Delta_\tau)\mathrm{list}$. It is extended to open terms by closing substitutions whose type parameters are ⊤⊤-closed relations. Then:

(i) (Theorem 4.15.) $\Gamma \vdash M =_{\mathrm{obs}} M' : \tau$ if and only if $\Gamma \vdash M\ \Delta\ M' : \tau$.

(ii) (Example 2.7, proved in §6.) Let $\mathrm{unit} = \forall \alpha.\, \alpha \to \alpha$ and $\Omega = \Lambda \alpha.\, \mathrm{fix}(\lambda x{:}\alpha.\, x)$. Every closed $G : \mathrm{unit}$ satisfies either $G =_{\mathrm{obs}} \Lambda \alpha.\, \lambda x{:}\alpha.\, x$ or $G =_{\mathrm{obs}} \Omega\, \mathrm{unit}$.

The two cases are distinct: the context $[-]\,(\mathrm{unit}\ \mathrm{list})\, \mathrm{nil}_{\mathrm{unit}}$ evaluates to $\mathrm{nil}$ for the identity and diverges for $\Omega\, \mathrm{unit}$. The term $\Lambda \alpha.\, \lambda x{:}\alpha.\, \Omega\, \alpha$ is observationally equivalent to $\Omega\, \mathrm{unit}$, by Examples 5.3 and 5.5 with Theorem 5.4: arriving at an abstraction is not itself an observation.

## Expansion

For (i): the relation $\Delta$ on open terms is compatible and substitutive (Proposition 4.6, the fundamental property). Each $\Delta_\tau$ applied to ⊤⊤-closed relations is ⊤⊤-closed (Lemma 4.11). ⊤⊤-closed relations satisfy fixpoint induction (Theorem 3.11), using the unwinding theorem for $\mathrm{fix}$ (Theorem 3.7). They also respect Kleene equivalence and $=_{\mathrm{obs}}$ (Lemma 3.14, Corollary 3.15). From these, $=_{\mathrm{obs}} \subseteq \Delta$ follows by composing reflexivity of $\Delta$ with $=_{\mathrm{obs}}$. For the converse, $\Delta$ is adequate at list types, through $\mathrm{Id} \top L \Leftrightarrow L \Downarrow \mathrm{nil}$ (Theorem 3.6 and Lemma 4.9), so it is contained in the largest adequate compatible substitutive relation.

For (ii), the direct §6 proof uses Lemma 6.1: for any frame stack $S$, the relation $\mathrm{graph}_S = \{(M, M') : S\, M =_{\mathrm{obs}} M'\}$ is ⊤⊤-closed. Fix a closed type $\tau$ and $M : \tau$, and let $S = \mathrm{Id} \circ (\mathrm{case}\ -\ \mathrm{of}\ \{\mathrm{nil} \Rightarrow M \mid h :: t \Rightarrow M\})$. By (i), $(G, G) \in \Delta_{\mathrm{unit}}() = \forall r.\, r^{\top\top} \to r^{\top\top}$, so $(G\, (\mathrm{unit}\ \mathrm{list}), G\, \tau) \in \mathrm{graph}_S \to \mathrm{graph}_S$. Since $(\mathrm{nil}_{\mathrm{unit}}, M) \in \mathrm{graph}_S$, this gives $\mathrm{case}\ (G\, (\mathrm{unit}\ \mathrm{list})\, \mathrm{nil}_{\mathrm{unit}})\ \mathrm{of}\ \{\cdots\} =_{\mathrm{obs}} G\, \tau\, M$. Whether $G\, (\mathrm{unit}\ \mathrm{list})\, \mathrm{nil}_{\mathrm{unit}}$ evaluates is independent of $\tau$ and $M$. If it does, $G\, \tau\, M =_{\mathrm{obs}} M$ for all $\tau, M$; if not, $G\, \tau\, M =_{\mathrm{obs}} \Omega\, \tau$ for all $\tau, M$. In both cases Kleene equivalence implies observational congruence (Corollary 4.16). Function and ∀-type extensionality (Theorems 5.2 and 5.4), with Examples 5.3 and 5.5, turn these pointwise statements into the two global alternatives.

Key unstated prerequisites needed before this node is ready for formalization:

- PolyPCF syntax, typing (Figure 2), call-by-name evaluation (Figure 3), frame stacks and their typing (Figure 6), and the structural termination relation with Theorem 3.6.
- Missing lemma: the PolyPCF unwinding theorem and fixpoint induction for ⊤⊤-closed relations (Theorems 3.7 and 3.11).
- The actions of Definitions 4.1–4.3, the logical relation of Figure 8, and its fundamental property (Proposition 4.6, Lemma 4.11).
- Function and ∀-type extensionality (Theorems 5.2 and 5.4), and Lemma 6.1 on graphs of frame stacks.

## Depends on

- [Contextual equivalence](../../programming-language-semantics/pcf-and-computational-adequacy/operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-equiv.md)

## Proof depends on

- [Contextual equivalence](../../programming-language-semantics/pcf-and-computational-adequacy/operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-equiv.md)
- [Contextual equivalence contains every adequate context-closed family](../../programming-language-semantics/pcf-and-computational-adequacy/operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-equiv-is-greatest.md)

## Sources

- A. M. Pitts, "Parametric polymorphism and operational equivalence", *Mathematical Structures in Computer Science* 10(3) (2000), 321–359, [https://doi.org/10.1017/s0960129500003066](https://doi.org/10.1017/s0960129500003066) (§2: PolyPCF, contextual equivalence observing nil at list types, Theorem 2.3 and Remark 2.4; §3: frame stacks, Theorem 3.6, Definitions 3.9–3.10; §4: Definitions 4.1–4.3, Figure 8 and Theorem 4.15; §5: Theorems 5.2 and 5.4, Examples 5.3 and 5.5; §6: Lemma 6.1 and the proof of Example 2.7).
