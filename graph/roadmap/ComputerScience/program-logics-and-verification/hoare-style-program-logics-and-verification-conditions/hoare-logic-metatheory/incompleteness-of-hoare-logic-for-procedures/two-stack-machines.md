# Two-stack machines

A two-stack machine is a deterministic multi-stack machine with exactly two stacks, $L$ and
$R$, over the same finite alphabet. Its control consists of a label and a register, each
ranging over a finite set with a specified initial value. Each label has a finite tree of
instructions. All functions in the instructions are given by finite tables.

One step executes the tree at the current label. Its instructions are:

- **Push** onto either stack a letter selected by the register.
- **Peek** or **pop** on either stack, updating the register from its old value and the
  observed top. Peek leaves the stack alone; pop removes the observed letter. On an empty
  stack both report a bottom value outside the alphabet and leave the stack empty.
- **Load** a new register value determined by the old one, or **branch** on a test of the
  register to select one of two subtrees.
- **Jump** to a label selected by the register, or **halt** by clearing the label.

Each path ends in a jump or a halt. A stack is a finite word of unbounded length, written
with its top first. On input $w$, execution starts with the initial control values, $R=w$
and $L$ empty. For the empty word both stacks are empty. The machine halts on $w$ if it
reaches a configuration with no label, irrespective of the register and stack contents.

## Depends on

- [Halting of a multi-stack machine on an input](../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-halts-on.md)

## Proof depends on

None.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Turing.FinTM2` and
  `Turing.initList` in `Computable.lean`, `Turing.TM2.Stmt`, `Turing.TM2.stepAux` and
  `Turing.TM2.step` in `StackTuringMachine.lean`, both under `Mathlib/Computability/TuringMachine/`.
  Here the input stack is $R$ and the designated output stack is $L$.
- ATLAS, `MetaMathlibExt.TM2Recursive.TM2HaltsOn` in
  `MathlibExt/Computability/TuringMachine/Recursive/Halts.lean`, for halting without an output condition.
