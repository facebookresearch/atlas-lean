# One-turn pushdown automaton

A pushdown automaton $M$ is one-turn when along every
computation from an initial configuration its stack first only grows and then only shrinks:
once a step has made the stack shorter, no later step makes it longer. Steps that keep the stack
height are allowed in both phases.
