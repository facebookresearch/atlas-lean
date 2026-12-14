# Rollback and replay for RAM histories

Suppose each operation of a RAM data structure takes at most $T(n)$ time in the worst case, where $n$ is the maximum size of the state at any single time in the histories under consideration. The data structure can be made partially retroactive with $O(T(n))$ time for operations at the present and $O((r+1)T(n))$ time for a valid insertion or deletion of an update with $r$ surviving later updates. For $r\ge 1$ the latter bound is $O(rT(n))$.

## Depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)
- [Replaying retroactive update histories](replaying-retroactive-update-histories.md)

## Proof depends on

None.

## Proof sketch

Log the updates and the changes that each execution makes to memory, including the old value before each write. Find the edit point by scanning backward through the update history, inspecting at most $r+1$ records. Reversing a log in reverse execution order restores the state before that execution. Undo the later updates, and undo the deleted update itself when deleting. For insertion, run the new update at the restored prefix. Then run the surviving later updates again in chronological order, with their original inputs but with newly recorded effects. By induction over this suffix, each rerun starts in exactly the state obtained by executing the edited history up to that point. Reusing the old effects rather than rerunning the operations would not establish this invariant.

Each logged effect costs constant time to reverse, and an execution incurs at most $O(T(n))$ effects and logging time. There are at most $r+1$ executions to undo and at most $r+1$ to perform. The bound is for valid edits: every update of the edited history must be legal in the state that replay reaches just before it. The source restricts its operations in this way (§2.4); the request interface does not. The bound does not charge a separate validity test.

## Sources

- [E. D. Demaine, J. Iacono and S. Langerman, “Retroactive data structures”](https://doi.org/10.1145/1240233.1240236), *ACM Transactions on Algorithms* 3(2), Article 13, 2007, §§2.3–2.4 and §3.1, Theorem 1. The extra $1$ accounts for the edited operation, including a change at the present.
