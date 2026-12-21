# Truth of a first-order Hoare triple for a while program

Let $L_1$ be a first-order language and $L_2$ a first-order extension, possibly $L_1$ itself. Programs use $L_1$ variables, terms and quantifier-free tests. Assertions are $L_2$ formulas. An interpretation $I$ of $L_2$ gives each function and predicate symbol a total interpretation on a common nonempty domain $D$. One example with $L_1=L_2$ is [First-order arithmetic as an assertion language](../hoare-logic/first-order-arithmetic-as-an-assertion-language.md).

A state $s$ assigns an element of $D$ to every register in a countably infinite set. A map $\delta$ sends a finite set of variables to distinct registers. A free variable $x$ has value $s(\delta(x))$ when evaluating terms and formulas in $I$; quantifiers range over $D$.

The while fragment has the following commands, without declarations or procedure calls. The register assignment stays fixed.

- An assignment $x:=e$ stores the current value of the term $e$ in register $\delta(x)$ and changes no other register.
- A compound command executes a finite list of commands in order, passing each final state to the next command. The empty list leaves the state unchanged.
- A conditional executes its first branch if its test holds and its second branch otherwise.
- A while loop tests before each iteration. A false test ends the loop in the current state; a true test starts the body, after which the test is repeated if the body terminates.

For assertions $P,Q$ and a command $A$, the triple $P\{A\}Q$ is **true in $I$** if the following holds for every $\delta$ covering the free variables of $P,Q$ and all variables of $A$, and every initial state $s$: if $P$ holds at $s$ and execution of $A$ terminates at $s'$, then $Q$ holds at $s'$ with the same $\delta$. No final state is required for a nonterminating execution.

## Depends on

No separate prerequisites. The languages, interpretation, states and commands are defined above. First-order arithmetic is only an example.

## Proof depends on

This definition has no proof prerequisites.

## Sources

- S. A. Cook, [*Soundness and completeness of an axiom system for program verification*](https://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf), *SIAM Journal on Computing* 7(1), 1978, §§2 and 3, pp. 71–74, and §5, p. 78, definition of truth for triples. The full language also permits blocks with declarations and non-recursive procedures.
