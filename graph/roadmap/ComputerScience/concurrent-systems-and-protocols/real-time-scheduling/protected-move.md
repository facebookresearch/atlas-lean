# Protected Move

A relaxed service step enforces resource admission and priority precedence due to a promoted,
resource-enabled lower-base-priority job. It *drops* ordinary CPU competition and release gates.
A job with a promoted rank must already hold a lock, so has already arrived in a reachable state.
Necessity under this relaxation is a sufficient test, not an exact test for the scheduler.
